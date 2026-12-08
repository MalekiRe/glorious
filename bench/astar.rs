// 2D weighted Grid A* pathfinding across 40 generated 256x256 terrain mazes
// using an explicit binary min-heap, Manhattan heuristic, and flat grid arrays.

const W: usize = 256;
const H: usize = 256;
const CELLS: usize = 65536;
const INF: i64 = 1_000_000_000_000;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
}

struct HeapNode { f: i64, g: i64, idx: usize }

#[inline]
fn node_less(a: &HeapNode, b: &HeapNode) -> bool {
    a.f < b.f || (a.f == b.f && a.idx < b.idx)
}

struct MinHeap { data: Vec<HeapNode> }

impl MinHeap {
    fn new() -> MinHeap { MinHeap { data: Vec::with_capacity(4096) } }
    fn clear(&mut self) { self.data.clear(); }

    fn push(&mut self, item: HeapNode) {
        let mut i = self.data.len();
        self.data.push(item);
        while i > 0 {
            let p = (i - 1) / 2;
            if node_less(&self.data[i], &self.data[p]) {
                self.data.swap(i, p);
                i = p;
            } else {
                break;
            }
        }
    }

    fn pop(&mut self) -> Option<HeapNode> {
        if self.data.is_empty() { return None; }
        let top = self.data.swap_remove(0);
        let len = self.data.len();
        let mut i: usize = 0;
        loop {
            let l = 2 * i + 1;
            let r = l + 1;
            let mut best = i;
            if l < len && node_less(&self.data[l], &self.data[best]) { best = l; }
            if r < len && node_less(&self.data[r], &self.data[best]) { best = r; }
            if best != i {
                self.data.swap(i, best);
                i = best;
            } else {
                break;
            }
        }
        Some(top)
    }
}

#[inline]
fn heuristic(x: usize, y: usize, gx: usize, gy: usize) -> i64 {
    let dx = x.abs_diff(gx) as i64;
    let dy = y.abs_diff(gy) as i64;
    dx + dy
}

fn fill_maze(grid: &mut [u8], rng: &mut Rng) {
    for cell in grid.iter_mut() {
        let r = rng.next() % 100;
        *cell = if r < 28 { 0 } else { (1 + rng.next() % 9) as u8 };
    }
    for b in 0..14 {
        let y = (16 + b * 17) % H;
        let gap1 = (rng.next() % (W as i64 - 8) + 4) as usize;
        let gap2 = (rng.next() % (W as i64 - 8) + 4) as usize;
        for x in 0..W {
            let near1 = x + 2 >= gap1 && x <= gap1 + 2;
            let near2 = x + 2 >= gap2 && x <= gap2 + 2;
            grid[y * W + x] = if !near1 && !near2 { 0 } else { 1 };
        }
    }
    for dy in 0..4 {
        for dx in 0..4 {
            grid[dy * W + dx] = 1;
            grid[(H - 1 - dy) * W + (W - 1 - dx)] = 1;
        }
    }
}

fn astar(
    grid: &[u8],
    g_score: &mut [i64],
    closed: &mut [u8],
    parent: &mut [i32],
    heap: &mut MinHeap,
    sx: usize, sy: usize, gx: usize, gy: usize,
) -> (i64, i64, i64) {
    g_score.fill(INF);
    closed.fill(0);
    parent.fill(-1);
    heap.clear();

    let start = sy * W + sx;
    let goal = gy * W + gx;
    g_score[start] = 0;
    heap.push(HeapNode { f: heuristic(sx, sy, gx, gy), g: 0, idx: start });

    let mut expanded: i64 = 0;
    let mut found = false;

    while let Some(cur) = heap.pop() {
        let u = cur.idx;
        if closed[u] != 0 { continue; }
        closed[u] = 1;
        expanded += 1;
        if u == goal {
            found = true;
            break;
        }
        let ux = u % W;
        let uy = u / W;
        let gu = cur.g;

        if ux > 0 {
            let v = u - 1;
            let cost = grid[v] as i64;
            if cost > 0 && closed[v] == 0 {
                let ng = gu + cost;
                if ng < g_score[v] {
                    g_score[v] = ng;
                    parent[v] = u as i32;
                    heap.push(HeapNode { f: ng + heuristic(ux - 1, uy, gx, gy), g: ng, idx: v });
                }
            }
        }
        if ux + 1 < W {
            let v = u + 1;
            let cost = grid[v] as i64;
            if cost > 0 && closed[v] == 0 {
                let ng = gu + cost;
                if ng < g_score[v] {
                    g_score[v] = ng;
                    parent[v] = u as i32;
                    heap.push(HeapNode { f: ng + heuristic(ux + 1, uy, gx, gy), g: ng, idx: v });
                }
            }
        }
        if uy > 0 {
            let v = u - W;
            let cost = grid[v] as i64;
            if cost > 0 && closed[v] == 0 {
                let ng = gu + cost;
                if ng < g_score[v] {
                    g_score[v] = ng;
                    parent[v] = u as i32;
                    heap.push(HeapNode { f: ng + heuristic(ux, uy - 1, gx, gy), g: ng, idx: v });
                }
            }
        }
        if uy + 1 < H {
            let v = u + W;
            let cost = grid[v] as i64;
            if cost > 0 && closed[v] == 0 {
                let ng = gu + cost;
                if ng < g_score[v] {
                    g_score[v] = ng;
                    parent[v] = u as i32;
                    heap.push(HeapNode { f: ng + heuristic(ux, uy + 1, gx, gy), g: ng, idx: v });
                }
            }
        }
    }

    if found {
        let mut steps: i64 = 0;
        let mut p = goal as i32;
        while p >= 0 && p as usize != start {
            steps += 1;
            p = parent[p as usize];
        }
        (g_score[goal], steps, expanded)
    } else {
        (-1, 0, expanded)
    }
}

fn main() {
    let mut rng = Rng { state: 777 };
    let mut grid = vec![1u8; CELLS];
    let mut g_score = vec![INF; CELLS];
    let mut closed = vec![0u8; CELLS];
    let mut parent = vec![-1i32; CELLS];
    let mut heap = MinHeap::new();

    let mut solved: i64 = 0;
    let mut total_cost: i64 = 0;
    let mut total_expanded: i64 = 0;
    let mut checksum: i64 = 0;

    for _ in 0..40 {
        fill_maze(&mut grid, &mut rng);
        let (cost, steps, expanded) = astar(&grid, &mut g_score, &mut closed, &mut parent, &mut heap, 1, 1, W - 2, H - 2);
        total_expanded += expanded;
        if cost >= 0 {
            solved += 1;
            total_cost += cost;
            checksum = (checksum * 31 + cost * 7 + steps * 13 + expanded) & 1099511627775;
        } else {
            checksum = (checksum * 31 + expanded) & 1099511627775;
        }
    }

    println!("{}", solved);
    println!("{}", total_cost);
    println!("{}", total_expanded);
    println!("{}", checksum);
}
