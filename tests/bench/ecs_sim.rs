// Sparse-set / SoA ECS physics & spatial-grid simulation: 20,000 entities over
// 100 ticks with velocity integration, wall bounce, periodic sparse-set
// despawn/respawn churn, and 2D spatial hash grid collision resolution.

const MAX_ENTITIES: usize = 24576;
const INIT_ENTITIES: usize = 20000;
const TICKS: i64 = 100;
const GRID_DIM: usize = 128;
const GRID_CELLS: usize = 16384;
const WORLD: f64 = 256.0;
const INV_CELL: f64 = 0.5;
const DT: f64 = 0.05;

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

struct World {
    sparse: Vec<i32>,
    dense_id: Vec<usize>,
    px: Vec<f64>,
    py: Vec<f64>,
    vx: Vec<f64>,
    vy: Vec<f64>,
    rad: Vec<f64>,
    cell_head: Vec<i32>,
    next_in_cell: Vec<i32>,
}

impl World {
    fn new() -> World {
        World {
            sparse: vec![-1i32; MAX_ENTITIES],
            dense_id: Vec::with_capacity(MAX_ENTITIES),
            px: Vec::with_capacity(MAX_ENTITIES),
            py: Vec::with_capacity(MAX_ENTITIES),
            vx: Vec::with_capacity(MAX_ENTITIES),
            vy: Vec::with_capacity(MAX_ENTITIES),
            rad: Vec::with_capacity(MAX_ENTITIES),
            cell_head: vec![-1i32; GRID_CELLS],
            next_in_cell: vec![-1i32; MAX_ENTITIES],
        }
    }

    fn spawn(&mut self, id: usize, x: f64, y: f64, vx: f64, vy: f64, rad: f64) {
        if self.sparse[id] < 0 {
            let idx = self.dense_id.len();
            self.sparse[id] = idx as i32;
            self.dense_id.push(id);
            self.px.push(x);
            self.py.push(y);
            self.vx.push(vx);
            self.vy.push(vy);
            self.rad.push(rad);
        }
    }

    fn despawn(&mut self, id: usize) {
        let slot = self.sparse[id];
        if slot >= 0 {
            let idx = slot as usize;
            let last = self.dense_id.len() - 1;
            let moved_id = self.dense_id[last];
            self.dense_id[idx] = moved_id;
            self.px[idx] = self.px[last];
            self.py[idx] = self.py[last];
            self.vx[idx] = self.vx[last];
            self.vy[idx] = self.vy[last];
            self.rad[idx] = self.rad[last];
            self.sparse[moved_id] = idx as i32;
            self.sparse[id] = -1;
            self.dense_id.pop();
            self.px.pop();
            self.py.pop();
            self.vx.pop();
            self.vy.pop();
            self.rad.pop();
        }
    }

    fn step(&mut self) -> i64 {
        let n = self.dense_id.len();

        // 1. Velocity integration and boundary bounce.
        for i in 0..n {
            let mut x = self.px[i] + self.vx[i] * DT;
            let mut y = self.py[i] + self.vy[i] * DT;
            let r = self.rad[i];
            if x < r { x = r; self.vx[i] = -self.vx[i]; }
            else if x > WORLD - r { x = WORLD - r; self.vx[i] = -self.vx[i]; }
            if y < r { y = r; self.vy[i] = -self.vy[i]; }
            else if y > WORLD - r { y = WORLD - r; self.vy[i] = -self.vy[i]; }
            self.px[i] = x;
            self.py[i] = y;
        }

        // 2. Rebuild uniform spatial hash grid.
        self.cell_head.fill(-1);

        for i in 0..n {
            let cx = ((self.px[i] * INV_CELL) as i64).clamp(0, GRID_DIM as i64 - 1) as usize;
            let cy = ((self.py[i] * INV_CELL) as i64).clamp(0, GRID_DIM as i64 - 1) as usize;
            let cell = cy * GRID_DIM + cx;
            self.next_in_cell[i] = self.cell_head[cell];
            self.cell_head[cell] = i as i32;
        }

        // 3. Spatial-cell neighbor collision accumulation.
        let mut collisions: i64 = 0;
        for i in 0..n {
            let xi = self.px[i];
            let yi = self.py[i];
            let ri = self.rad[i];
            let cx = ((xi * INV_CELL) as i64).clamp(0, GRID_DIM as i64 - 1);
            let cy = ((yi * INV_CELL) as i64).clamp(0, GRID_DIM as i64 - 1);

            let min_cy = if cy > 0 { cy - 1 } else { 0 };
            let max_cy = if cy + 1 < GRID_DIM as i64 { cy + 1 } else { GRID_DIM as i64 - 1 };
            let min_cx = if cx > 0 { cx - 1 } else { 0 };
            let max_cx = if cx + 1 < GRID_DIM as i64 { cx + 1 } else { GRID_DIM as i64 - 1 };

            for ny in min_cy..=max_cy {
                let row = ny as usize * GRID_DIM;
                for nx in min_cx..=max_cx {
                    let mut cur = self.cell_head[row + nx as usize];
                    while cur >= 0 {
                        let j = cur as usize;
                        if j > i {
                            let dx = self.px[j] - xi;
                            let dy = self.py[j] - yi;
                            let min_d = ri + self.rad[j];
                            let d2 = dx * dx + dy * dy;
                            if d2 < min_d * min_d && d2 > 1.0e-12 {
                                collisions += 1;
                                let dist = d2.sqrt();
                                let inv_d = 1.0 / dist;
                                let nrm_x = dx * inv_d;
                                let nrm_y = dy * inv_d;
                                let rvx = self.vx[j] - self.vx[i];
                                let rvy = self.vy[j] - self.vy[i];
                                let vn = rvx * nrm_x + rvy * nrm_y;
                                if vn < 0.0 {
                                    let imp = -0.5 * vn;
                                    self.vx[i] -= imp * nrm_x;
                                    self.vy[i] -= imp * nrm_y;
                                    self.vx[j] += imp * nrm_x;
                                    self.vy[j] += imp * nrm_y;
                                }
                            }
                        }
                        cur = self.next_in_cell[j];
                    }
                }
            }
        }
        collisions
    }
}

fn main() {
    let mut rng = Rng { state: 5150 };
    let mut world = World::new();

    for id in 0..INIT_ENTITIES {
        let x = 2.0 + rng.uniform() * (WORLD - 4.0);
        let y = 2.0 + rng.uniform() * (WORLD - 4.0);
        let vx = rng.uniform() * 16.0 - 8.0;
        let vy = rng.uniform() * 16.0 - 8.0;
        let rad = 0.45 + rng.uniform() * 0.45;
        world.spawn(id, x, y, vx, vy, rad);
    }

    let mut next_spawn_id: usize = INIT_ENTITIES;
    let mut total_collisions: i64 = 0;
    for tick in 0..TICKS {
        total_collisions += world.step();

        if tick % 15 == 14 {
            for _ in 0..256 {
                let victim = (rng.next() as usize) % MAX_ENTITIES;
                world.despawn(victim);
                let sid = next_spawn_id % MAX_ENTITIES;
                next_spawn_id += 1;
                let x = 2.0 + rng.uniform() * (WORLD - 4.0);
                let y = 2.0 + rng.uniform() * (WORLD - 4.0);
                let vx = rng.uniform() * 16.0 - 8.0;
                let vy = rng.uniform() * 16.0 - 8.0;
                let rad = 0.45 + rng.uniform() * 0.45;
                world.spawn(sid, x, y, vx, vy, rad);
            }
        }
    }

    let mut pos_sum = 0.0;
    let mut vel_energy = 0.0;
    for i in 0..world.dense_id.len() {
        pos_sum += world.px[i] * 0.01 + world.py[i] * 0.02;
        vel_energy += world.vx[i] * world.vx[i] + world.vy[i] * world.vy[i];
    }

    println!("{}", world.dense_id.len());
    println!("{}", total_collisions);
    println!("{}", (vel_energy * 10.0) as i64);
    println!("{}", (pos_sum * 1000.0) as i64);
}
