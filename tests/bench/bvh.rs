// 3D Bounding Volume Hierarchy (BVH): top-down build with 8-bin Surface Area
// Heuristic (SAH) partitioning over 16,384 3D spheres, followed by 150,000
// iterative stack-based ray-AABB / ray-sphere intersection queries.

#[derive(Clone, Copy)]
struct Vec3 { x: f64, y: f64, z: f64 }

#[inline]
fn vec3(x: f64, y: f64, z: f64) -> Vec3 { Vec3 { x, y, z } }
#[inline]
fn fmin(a: f64, b: f64) -> f64 { if a < b { a } else { b } }
#[inline]
fn fmax(a: f64, b: f64) -> f64 { if a > b { a } else { b } }

impl Vec3 {
    #[inline]
    fn sub(self, b: Vec3) -> Vec3 { vec3(self.x - b.x, self.y - b.y, self.z - b.z) }
    #[inline]
    fn dot(self, b: Vec3) -> f64 { self.x * b.x + self.y * b.y + self.z * b.z }
    #[inline]
    fn normalized(self) -> Vec3 {
        let inv = 1.0 / (self.x * self.x + self.y * self.y + self.z * self.z).sqrt();
        vec3(self.x * inv, self.y * inv, self.z * inv)
    }
    #[inline]
    fn axis(self, ax: usize) -> f64 {
        if ax == 0 { self.x } else if ax == 1 { self.y } else { self.z }
    }
}

#[derive(Clone, Copy)]
struct Aabb { min: Vec3, max: Vec3 }

impl Aabb {
    #[inline]
    fn empty() -> Aabb {
        Aabb { min: vec3(1.0e30, 1.0e30, 1.0e30), max: vec3(-1.0e30, -1.0e30, -1.0e30) }
    }
    #[inline]
    fn union_box(&self, b: &Aabb) -> Aabb {
        Aabb {
            min: vec3(fmin(self.min.x, b.min.x), fmin(self.min.y, b.min.y), fmin(self.min.z, b.min.z)),
            max: vec3(fmax(self.max.x, b.max.x), fmax(self.max.y, b.max.y), fmax(self.max.z, b.max.z)),
        }
    }
    #[inline]
    fn union_point(&self, p: Vec3) -> Aabb {
        Aabb {
            min: vec3(fmin(self.min.x, p.x), fmin(self.min.y, p.y), fmin(self.min.z, p.z)),
            max: vec3(fmax(self.max.x, p.x), fmax(self.max.y, p.y), fmax(self.max.z, p.z)),
        }
    }
    #[inline]
    fn area(&self) -> f64 {
        let dx = self.max.x - self.min.x;
        let dy = self.max.y - self.min.y;
        let dz = self.max.z - self.min.z;
        if dx < 0.0 || dy < 0.0 || dz < 0.0 { 0.0 }
        else { 2.0 * (dx * dy + dy * dz + dz * dx) }
    }
    #[inline]
    fn hit(&self, orig: Vec3, inv_dir: Vec3, t_max: f64) -> f64 {
        let tx1 = (self.min.x - orig.x) * inv_dir.x;
        let tx2 = (self.max.x - orig.x) * inv_dir.x;
        let mut tmin = fmin(tx1, tx2);
        let mut tmax = fmax(tx1, tx2);

        let ty1 = (self.min.y - orig.y) * inv_dir.y;
        let ty2 = (self.max.y - orig.y) * inv_dir.y;
        tmin = fmax(tmin, fmin(ty1, ty2));
        tmax = fmin(tmax, fmax(ty1, ty2));

        let tz1 = (self.min.z - orig.z) * inv_dir.z;
        let tz2 = (self.max.z - orig.z) * inv_dir.z;
        tmin = fmax(tmin, fmin(tz1, tz2));
        tmax = fmin(tmax, fmax(tz1, tz2));

        if tmax >= fmax(0.0, tmin) && tmin < t_max { tmin } else { 1.0e30 }
    }
}

struct Prim { center: Vec3, radius: f64, bounds: Aabb, id: usize }

struct BvhNode {
    bounds: Aabb,
    left_or_first: usize,
    right_or_count: usize,
    is_leaf: bool,
}

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
    fn uniform(&mut self) -> f64 {
        (self.next() % 100000) as f64 / 100000.0
    }
}

fn build_node(nodes: &mut Vec<BvhNode>, prims: &[Prim], order: &mut [usize], start: usize, end: usize) -> usize {
    let node_idx = nodes.len();
    nodes.push(BvhNode { bounds: Aabb::empty(), left_or_first: start, right_or_count: end - start, is_leaf: true });

    let mut bounds = Aabb::empty();
    let mut cent_bounds = Aabb::empty();
    for i in start..end {
        let p = &prims[order[i]];
        bounds = bounds.union_box(&p.bounds);
        cent_bounds = cent_bounds.union_point(p.center);
    }
    nodes[node_idx].bounds = bounds;

    let count = end - start;
    if count <= 4 {
        return node_idx;
    }

    let ex = cent_bounds.max.x - cent_bounds.min.x;
    let ey = cent_bounds.max.y - cent_bounds.min.y;
    let ez = cent_bounds.max.z - cent_bounds.min.z;
    let axis: usize = if ex >= ey && ex >= ez { 0 } else if ey >= ez { 1 } else { 2 };
    let cmin = cent_bounds.min.axis(axis);
    let cmax = cent_bounds.max.axis(axis);
    let extent = cmax - cmin;

    if extent < 1.0e-9 {
        return node_idx;
    }

    let mut bin_bounds = [Aabb::empty(); 8];
    let mut bin_counts = [0usize; 8];
    let scale = 8.0 / extent;
    for i in start..end {
        let p = &prims[order[i]];
        let raw = ((p.center.axis(axis) - cmin) * scale) as i64;
        let b = raw.clamp(0, 7) as usize;
        bin_counts[b] += 1;
        bin_bounds[b] = bin_bounds[b].union_box(&p.bounds);
    }

    let mut left_area = [0.0f64; 7];
    let mut left_count = [0usize; 7];
    let mut lb = Aabb::empty();
    let mut lc = 0usize;
    for b in 0..7 {
        lc += bin_counts[b];
        lb = lb.union_box(&bin_bounds[b]);
        left_count[b] = lc;
        left_area[b] = lb.area();
    }

    let mut best_cost = 1.0e30;
    let mut best_split = 4usize;
    let mut rb = Aabb::empty();
    let mut rc = 0usize;
    for b in (1..8).rev() {
        let split = b - 1;
        rc += bin_counts[b];
        rb = rb.union_box(&bin_bounds[b]);
        let cost = (left_count[split] as f64) * left_area[split] + (rc as f64) * rb.area();
        if cost < best_cost && left_count[split] > 0 && rc > 0 {
            best_cost = cost;
            best_split = b;
        }
    }

    let split_pos = cmin + extent * (best_split as f64 / 8.0);
    let mut mid = start;
    let mut j = end;
    while mid < j {
        if prims[order[mid]].center.axis(axis) < split_pos {
            mid += 1;
        } else {
            j -= 1;
            order.swap(mid, j);
        }
    }
    if mid == start || mid == end { mid = start + count / 2; }

    let left = build_node(nodes, prims, order, start, mid);
    let right = build_node(nodes, prims, order, mid, end);
    nodes[node_idx].left_or_first = left;
    nodes[node_idx].right_or_count = right;
    nodes[node_idx].is_leaf = false;
    node_idx
}

#[inline]
fn safe_inv(d: f64) -> f64 {
    if d.abs() < 1.0e-12 { if d < 0.0 { -1.0e12 } else { 1.0e12 } } else { 1.0 / d }
}

#[inline]
fn intersect_sphere(p: &Prim, orig: Vec3, dir: Vec3, best_t: f64) -> f64 {
    let oc = orig.sub(p.center);
    let b = oc.dot(dir);
    let c = oc.dot(oc) - p.radius * p.radius;
    let disc = b * b - c;
    if disc < 0.0 {
        1.0e30
    } else {
        let root = disc.sqrt();
        let t0 = -b - root;
        if t0 > 0.0001 && t0 < best_t {
            t0
        } else {
            let t1 = -b + root;
            if t1 > 0.0001 && t1 < best_t { t1 } else { 1.0e30 }
        }
    }
}

fn trace_ray(nodes: &[BvhNode], prims: &[Prim], order: &[usize], orig: Vec3, dir: Vec3) -> (usize, f64) {
    let inv_dir = vec3(safe_inv(dir.x), safe_inv(dir.y), safe_inv(dir.z));
    let mut best_t = 1.0e30;
    let mut best_id = 0usize;
    let mut hit_any = false;

    if nodes[0].bounds.hit(orig, inv_dir, best_t) < 1.0e29 {
        let mut stack = [0usize; 64];
        let mut sp = 1usize;
        stack[0] = 0;

        while sp > 0 {
            sp -= 1;
            let idx = stack[sp];
            let node = &nodes[idx];
            if node.is_leaf {
                let first = node.left_or_first;
                let end = first + node.right_or_count;
                for i in first..end {
                    let p = &prims[order[i]];
                    let t = intersect_sphere(p, orig, dir, best_t);
                    if t < best_t {
                        best_t = t;
                        best_id = p.id;
                        hit_any = true;
                    }
                }
            } else {
                let l = node.left_or_first;
                let r = node.right_or_count;
                let dl = nodes[l].bounds.hit(orig, inv_dir, best_t);
                let dr = nodes[r].bounds.hit(orig, inv_dir, best_t);
                if dl < dr {
                    if dr < best_t { stack[sp] = r; sp += 1; }
                    if dl < best_t { stack[sp] = l; sp += 1; }
                } else {
                    if dl < best_t { stack[sp] = l; sp += 1; }
                    if dr < best_t { stack[sp] = r; sp += 1; }
                }
            }
        }
    }
    if hit_any { (best_id + 1, best_t) } else { (0, 0.0) }
}

fn main() {
    let n_prims: usize = 16384;
    let n_rays: usize = 150000;
    let mut rng = Rng { state: 4242 };

    let mut prims = Vec::with_capacity(n_prims);
    let mut order = Vec::with_capacity(n_prims);
    for i in 0..n_prims {
        let cx = rng.uniform() * 100.0 - 50.0;
        let cy = rng.uniform() * 100.0 - 50.0;
        let cz = rng.uniform() * 100.0 - 50.0;
        let rad = 0.25 + rng.uniform() * 0.75;
        let bounds = Aabb {
            min: vec3(cx - rad, cy - rad, cz - rad),
            max: vec3(cx + rad, cy + rad, cz + rad),
        };
        prims.push(Prim { center: vec3(cx, cy, cz), radius: rad, bounds, id: i });
        order.push(i);
    }

    let mut nodes = Vec::with_capacity(n_prims * 2);
    build_node(&mut nodes, &prims, &mut order, 0, n_prims);

    let mut hits: i64 = 0;
    let mut checksum: i64 = 0;
    for _ in 0..n_rays {
        let ox = rng.uniform() * 120.0 - 60.0;
        let oy = rng.uniform() * 120.0 - 60.0;
        let oz = -70.0 + rng.uniform() * 20.0;
        let tx = rng.uniform() * 80.0 - 40.0;
        let ty = rng.uniform() * 80.0 - 40.0;
        let tz = rng.uniform() * 80.0 - 40.0;
        let orig = vec3(ox, oy, oz);
        let dir = vec3(tx - ox, ty - oy, tz - oz).normalized();
        let (hid, t) = trace_ray(&nodes, &prims, &order, orig, dir);
        if hid > 0 {
            hits += 1;
            let q = (t * 1000.0) as i64;
            checksum = (checksum * 31 + hid as i64 * 17 + q) & 1099511627775;
        }
    }

    println!("{}", nodes.len());
    println!("{}", hits);
    println!("{}", checksum);
}
