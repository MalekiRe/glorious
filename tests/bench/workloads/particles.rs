// A particle simulation: 20,000 particles in a box fall under gravity,
// bounce off the walls and push each other apart when they come close. The
// neighbours are found through a uniform grid rebuilt every step; 200
// steps. The particles are structs in a `Vec`, and so are the grid's cells.

struct Rng {
    state: i64,
}
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
    fn below(&mut self, n: i64) -> i64 {
        self.next() % n
    }
}

struct Particle {
    x: f64,
    y: f64,
    vx: f64,
    vy: f64,
    fx: f64,
    fy: f64,
}

const WIDTH: f64 = 1000.0;
const HEIGHT: f64 = 1000.0;
// Particles nearer than this push each other apart; the grid's cells are
// as wide.
const REACH: f64 = 4.0;
const COLUMNS: i64 = 250;
const ROWS: i64 = 250;
const STIFFNESS: f64 = 20.0;
const GRAVITY: f64 = -0.5;
const DT: f64 = 0.05;
const BOUNCE: f64 = 0.9;

struct World {
    particles: Vec<Particle>,
    cells: Vec<Vec<usize>>,
    contacts: i64,
}

fn cell_of(x: f64, columns: i64) -> i64 {
    ((x / REACH) as i64).clamp(0, columns - 1)
}

impl World {
    fn new(rng: &mut Rng, n: i64) -> World {
        let mut particles = Vec::with_capacity(n as usize);
        for _ in 0..n {
            let x = rng.below(1000000) as f64 / 1000.0;
            let y = rng.below(1000000) as f64 / 1000.0;
            let vx = (rng.below(2001) - 1000) as f64 / 100.0;
            let vy = (rng.below(2001) - 1000) as f64 / 100.0;
            particles.push(Particle { x, y, vx, vy, fx: 0.0, fy: 0.0 });
        }
        let cells = (0..COLUMNS * ROWS).map(|_| Vec::new()).collect();
        World { particles, cells, contacts: 0 }
    }

    fn fill_grid(&mut self) {
        for cell in &mut self.cells {
            cell.clear();
        }
        for (i, p) in self.particles.iter().enumerate() {
            let cell = cell_of(p.y, ROWS) * COLUMNS + cell_of(p.x, COLUMNS);
            self.cells[cell as usize].push(i);
        }
    }

    // The push between `i` and every later particle in cell `cell`.
    fn push_apart(&mut self, i: usize, cell: usize) {
        for &j in &self.cells[cell] {
            if j <= i {
                continue;
            }
            let dx = self.particles[j].x - self.particles[i].x;
            let dy = self.particles[j].y - self.particles[i].y;
            let d2 = dx * dx + dy * dy;
            if d2 < REACH * REACH && d2 > 0.0 {
                let d = d2.sqrt();
                let f = STIFFNESS * (REACH - d) / d;
                self.particles[i].fx -= f * dx;
                self.particles[i].fy -= f * dy;
                self.particles[j].fx += f * dx;
                self.particles[j].fy += f * dy;
                self.contacts += 1;
            }
        }
    }

    fn forces(&mut self) {
        for p in &mut self.particles {
            p.fx = 0.0;
            p.fy = 0.0;
        }
        for i in 0..self.particles.len() {
            let cx = cell_of(self.particles[i].x, COLUMNS);
            let cy = cell_of(self.particles[i].y, ROWS);
            for y in (cy - 1).max(0)..=(cy + 1).min(ROWS - 1) {
                for x in (cx - 1).max(0)..=(cx + 1).min(COLUMNS - 1) {
                    self.push_apart(i, (y * COLUMNS + x) as usize);
                }
            }
        }
    }

    fn integrate(&mut self) {
        for p in &mut self.particles {
            p.vx += p.fx * DT;
            p.vy += (p.fy + GRAVITY) * DT;
            p.x += p.vx * DT;
            p.y += p.vy * DT;
            if p.x < 0.0 {
                p.x = -p.x;
                p.vx = -p.vx * BOUNCE;
            }
            if p.x > WIDTH {
                p.x = 2.0 * WIDTH - p.x;
                p.vx = -p.vx * BOUNCE;
            }
            if p.y < 0.0 {
                p.y = -p.y;
                p.vy = -p.vy * BOUNCE;
            }
            if p.y > HEIGHT {
                p.y = 2.0 * HEIGHT - p.y;
                p.vy = -p.vy * BOUNCE;
            }
        }
    }

    fn step(&mut self) {
        self.fill_grid();
        self.forces();
        self.integrate();
    }
}

fn main() {
    let mut rng = Rng { state: 7 };
    let mut world = World::new(&mut rng, 20000);
    for s in 0..200 {
        world.step();
        if s % 50 == 49 {
            let mut energy = 0.0;
            let mut height = 0.0;
            for p in &world.particles {
                energy += 0.5 * (p.vx * p.vx + p.vy * p.vy);
                height += p.y;
            }
            println!("step {}: energy {}, mean height {}, contacts {}", s + 1, energy as i64, (height / 20.0) as i64, world.contacts);
        }
    }
    let mut checksum = 0i64;
    for p in &world.particles {
        checksum = (checksum * 31 + (p.x * 100.0) as i64 + (p.y * 100.0) as i64 * 7) % 1000000007;
    }
    println!("{}", checksum);
}
