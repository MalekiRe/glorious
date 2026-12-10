// An entity-component-system game loop, in the style of covey's fleet: two
// fleets of ships fight for 1,000 ticks. Entities are generational
// numbers; each component lives in a sparse set; systems are functions
// that walk one component's dense array and look the others up; spawning
// and despawning wait in a command buffer applied at the end of each tick.
// Ships steer toward their target, pick the nearest enemy in range through
// a grid, and fire shots that fly to where the target was; the dead are
// despawned and replaced. All coordinates are integers.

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

const NONE: usize = usize::MAX;
const SIZE: i64 = 100000;
const CELL: i64 = 2000;
const CELLS: i64 = 50;
const RANGE: i64 = 3000;
const SHIPS_PER_TEAM: i64 = 2500;

#[derive(Clone, Copy, PartialEq)]
struct Entity {
    index: usize,
    generation: i64,
}

// ---- Storage: a sparse set for each component.

struct Store<T> {
    dense: Vec<T>,
    owners: Vec<Entity>,
    slots: Vec<usize>,
}

impl<T> Store<T> {
    fn new() -> Store<T> {
        Store { dense: Vec::new(), owners: Vec::new(), slots: Vec::new() }
    }

    fn slot(&self, e: Entity) -> usize {
        match self.slots.get(e.index) {
            Some(&k) if k != NONE && self.owners[k].generation == e.generation => k,
            _ => NONE,
        }
    }

    fn insert(&mut self, e: Entity, value: T) {
        if self.slots.len() <= e.index {
            self.slots.resize(e.index + 1, NONE);
        }
        let k = self.slots[e.index];
        if k != NONE {
            self.dense[k] = value;
            self.owners[k] = e;
        } else {
            self.slots[e.index] = self.dense.len();
            self.dense.push(value);
            self.owners.push(e);
        }
    }

    fn remove(&mut self, e: Entity) {
        let k = self.slot(e);
        if k != NONE {
            let last = self.dense.len() - 1;
            let moved = self.owners[last];
            self.dense.swap_remove(k);
            self.owners.swap_remove(k);
            if k != last {
                self.slots[moved.index] = k;
            }
            self.slots[e.index] = NONE;
        }
    }
}

// ---- Components.

#[derive(Clone, Copy)]
struct Position {
    x: i64,
    y: i64,
}
#[derive(Clone, Copy)]
struct Velocity {
    dx: i64,
    dy: i64,
}
#[derive(Clone, Copy)]
struct Health {
    hp: i64,
}
#[derive(Clone, Copy)]
struct Weapon {
    damage: i64,
    cooldown: i64,
    ready_at: i64,
}
#[derive(Clone, Copy)]
struct Shot {
    target: Entity,
    damage: i64,
    #[allow(dead_code)]
    team: i64,
}

enum Command {
    SpawnShip(i64),
    SpawnShot(Position, Velocity, Shot),
    Despawn(Entity),
}

struct World {
    generations: Vec<i64>,
    free: Vec<usize>,
    positions: Store<Position>,
    velocities: Store<Velocity>,
    healths: Store<Health>,
    teams: Store<i64>,
    weapons: Store<Weapon>,
    targets: Store<Entity>,
    shots: Store<Shot>,
    lifetimes: Store<i64>,
    commands: Vec<Command>,
    grid: Vec<Vec<Entity>>,
    tick: i64,
    fired: i64,
    hits: i64,
    kills: [i64; 2],
}

impl World {
    fn new() -> World {
        World {
            generations: Vec::new(),
            free: Vec::new(),
            positions: Store::new(),
            velocities: Store::new(),
            healths: Store::new(),
            teams: Store::new(),
            weapons: Store::new(),
            targets: Store::new(),
            shots: Store::new(),
            lifetimes: Store::new(),
            commands: Vec::new(),
            grid: (0..CELLS * CELLS).map(|_| Vec::new()).collect(),
            tick: 0,
            fired: 0,
            hits: 0,
            kills: [0, 0],
        }
    }

    fn alive(&self, e: Entity) -> bool {
        self.generations.get(e.index) == Some(&e.generation)
    }

    fn spawn(&mut self) -> Entity {
        match self.free.pop() {
            Some(i) => Entity { index: i, generation: self.generations[i] },
            None => {
                self.generations.push(0);
                Entity { index: self.generations.len() - 1, generation: 0 }
            }
        }
    }

    fn despawn(&mut self, e: Entity) {
        if !self.alive(e) {
            return;
        }
        self.positions.remove(e);
        self.velocities.remove(e);
        self.healths.remove(e);
        self.teams.remove(e);
        self.weapons.remove(e);
        self.targets.remove(e);
        self.shots.remove(e);
        self.lifetimes.remove(e);
        self.generations[e.index] += 1;
        self.free.push(e.index);
    }

    fn spawn_ship(&mut self, rng: &mut Rng, team: i64) {
        let e = self.spawn();
        let x = rng.below(SIZE / 2) + team * (SIZE / 2);
        let y = rng.below(SIZE);
        self.positions.insert(e, Position { x, y });
        let dx = rng.below(81) - 40;
        let dy = rng.below(81) - 40;
        self.velocities.insert(e, Velocity { dx, dy });
        self.healths.insert(e, Health { hp: 100 });
        self.teams.insert(e, team);
        let damage = 5 + rng.below(11);
        let cooldown = 8 + rng.below(8);
        self.weapons.insert(e, Weapon { damage, cooldown, ready_at: 0 });
    }

    fn apply_commands(&mut self, rng: &mut Rng) {
        for command in std::mem::take(&mut self.commands) {
            match command {
                Command::SpawnShip(team) => self.spawn_ship(rng, team),
                Command::SpawnShot(p, v, s) => {
                    let e = self.spawn();
                    self.positions.insert(e, p);
                    self.velocities.insert(e, v);
                    self.shots.insert(e, s);
                    self.lifetimes.insert(e, 12);
                }
                Command::Despawn(e) => self.despawn(e),
            }
        }
    }
}

fn wrap(v: i64) -> i64 {
    if v < 0 {
        v + SIZE
    } else if v >= SIZE {
        v - SIZE
    } else {
        v
    }
}

fn isqrt(n: i64) -> i64 {
    if n < 2 {
        return n;
    }
    let mut x = n;
    let mut y = (x + 1) / 2;
    while y < x {
        x = y;
        y = (x + n / x) / 2;
    }
    x
}

fn dist2(p: Position, q: Position) -> i64 {
    (q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y)
}

// ---- Systems.

// Every ship steers toward its target, if it has one, then everything moves.
fn movement(w: &mut World) {
    for k in 0..w.velocities.dense.len() {
        let e = w.velocities.owners[k];
        let at = w.positions.slot(e);
        let p = w.positions.dense[at];
        let mut v = w.velocities.dense[k];
        let t = w.targets.slot(e);
        if t != NONE {
            let tp = w.positions.slot(w.targets.dense[t]);
            if tp != NONE {
                let q = w.positions.dense[tp];
                v.dx = (v.dx + 2 * (q.x - p.x).signum()).clamp(-60, 60);
                v.dy = (v.dy + 2 * (q.y - p.y).signum()).clamp(-60, 60);
                w.velocities.dense[k] = v;
            }
        }
        w.positions.dense[at] = Position { x: wrap(p.x + v.dx), y: wrap(p.y + v.dy) };
    }
}

fn fill_grid(w: &mut World) {
    for cell in &mut w.grid {
        cell.clear();
    }
    for &e in &w.teams.owners {
        let p = w.positions.dense[w.positions.slot(e)];
        w.grid[(p.y / CELL * CELLS + p.x / CELL) as usize].push(e);
    }
}

// The nearest enemy within range, through the grid.
fn nearest_enemy(w: &World, p: Position, team: i64) -> Option<Entity> {
    let cx = p.x / CELL;
    let cy = p.y / CELL;
    let mut best: Option<Entity> = None;
    let mut best_d = RANGE * RANGE + 1;
    for y in (cy - 2).clamp(0, CELLS - 1)..=(cy + 2).clamp(0, CELLS - 1) {
        for x in (cx - 2).clamp(0, CELLS - 1)..=(cx + 2).clamp(0, CELLS - 1) {
            for &other in &w.grid[(y * CELLS + x) as usize] {
                if w.teams.dense[w.teams.slot(other)] == team {
                    continue;
                }
                let d = dist2(p, w.positions.dense[w.positions.slot(other)]);
                let closer = match best {
                    Some(b) => d < best_d || (d == best_d && other.index < b.index),
                    None => d < best_d,
                };
                if closer {
                    best = Some(other);
                    best_d = d;
                }
            }
        }
    }
    best
}

// Ships without a living target in range look for one, every fourth tick.
fn targeting(w: &mut World) {
    for k in 0..w.weapons.dense.len() {
        let e = w.weapons.owners[k];
        if (e.index as i64 + w.tick) % 4 != 0 {
            continue;
        }
        let p = w.positions.dense[w.positions.slot(e)];
        let t = w.targets.slot(e);
        let keep = t != NONE && {
            let tp = w.positions.slot(w.targets.dense[t]);
            tp != NONE && dist2(p, w.positions.dense[tp]) <= RANGE * RANGE
        };
        if !keep {
            let team = w.teams.dense[w.teams.slot(e)];
            match nearest_enemy(w, p, team) {
                Some(target) => w.targets.insert(e, target),
                None => w.targets.remove(e),
            }
        }
    }
}

// Ships whose weapon is ready fire at their target.
fn firing(w: &mut World) {
    for k in 0..w.weapons.dense.len() {
        let e = w.weapons.owners[k];
        let weapon = w.weapons.dense[k];
        let t = w.targets.slot(e);
        if weapon.ready_at > w.tick || t == NONE {
            continue;
        }
        let target = w.targets.dense[t];
        let tp = w.positions.slot(target);
        if tp == NONE {
            continue;
        }
        let p = w.positions.dense[w.positions.slot(e)];
        let q = w.positions.dense[tp];
        let dx = q.x - p.x;
        let dy = q.y - p.y;
        let d = isqrt(dx * dx + dy * dy) + 1;
        let team = w.teams.dense[w.teams.slot(e)];
        w.commands.push(Command::SpawnShot(p, Velocity { dx: dx * 400 / d, dy: dy * 400 / d }, Shot { target, damage: weapon.damage, team }));
        w.weapons.dense[k].ready_at = w.tick + weapon.cooldown;
        w.fired += 1;
    }
}

// Shots that reach their target hurt it; all of them burn out in time.
fn shots(w: &mut World) {
    for k in 0..w.shots.dense.len() {
        let e = w.shots.owners[k];
        let shot = w.shots.dense[k];
        let p = w.positions.dense[w.positions.slot(e)];
        let l = w.lifetimes.slot(e);
        w.lifetimes.dense[l] -= 1;
        let mut spent = w.lifetimes.dense[l] <= 0;
        let tp = w.positions.slot(shot.target);
        if tp != NONE && dist2(p, w.positions.dense[tp]) < 300 * 300 {
            let h = w.healths.slot(shot.target);
            w.healths.dense[h].hp -= shot.damage;
            w.hits += 1;
            spent = true;
        }
        if spent {
            w.commands.push(Command::Despawn(e));
        }
    }
}

// The dead are despawned, counted for the other team, and replaced.
fn deaths(w: &mut World) {
    for k in 0..w.healths.dense.len() {
        if w.healths.dense[k].hp <= 0 {
            let e = w.healths.owners[k];
            let team = w.teams.dense[w.teams.slot(e)];
            w.kills[(1 - team) as usize] += 1;
            w.commands.push(Command::Despawn(e));
            w.commands.push(Command::SpawnShip(team));
        }
    }
}

fn report(w: &World) {
    let mut ships = [0, 0];
    let mut hp = 0;
    for (&team, &e) in w.teams.dense.iter().zip(&w.teams.owners) {
        ships[team as usize] += 1;
        hp += w.healths.dense[w.healths.slot(e)].hp;
    }
    println!("tick {}: ships {}/{}, shots in flight {}, fired {}, hits {}, kills {}/{}, hp {}, entities {}",
        w.tick, ships[0], ships[1], w.shots.dense.len(), w.fired, w.hits, w.kills[0], w.kills[1], hp, w.generations.len());
}

fn main() {
    let mut rng = Rng { state: 31337 };
    let mut w = World::new();
    for i in 0..SHIPS_PER_TEAM * 2 {
        w.spawn_ship(&mut rng, i % 2);
    }
    while w.tick < 1000 {
        movement(&mut w);
        fill_grid(&mut w);
        targeting(&mut w);
        firing(&mut w);
        shots(&mut w);
        deaths(&mut w);
        w.apply_commands(&mut rng);
        w.tick += 1;
        if w.tick % 250 == 0 {
            report(&w);
        }
    }
    let mut checksum = 0;
    for p in &w.positions.dense {
        checksum = (checksum * 31 + p.x * 7 + p.y) % 1000000007;
    }
    println!("{}", checksum);
}
