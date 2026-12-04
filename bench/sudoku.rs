// A sudoku solver: backtracking search over the cell with the fewest
// candidates, with the digits used in each row, column and box kept as bit
// sets. Puzzles are made by blanking cells of shuffled solved grids.

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 { self.state = (self.state * 1103515245 + 12345) & 2147483647; self.state / 16 }
}

struct Board { cells: [i64; 81], rows: [i64; 9], cols: [i64; 9], boxes: [i64; 9] }

fn box_of(i: usize) -> usize { i / 27 * 3 + i % 9 / 3 }

impl Board {
    fn new(cells: [i64; 81]) -> Board {
        let mut b = Board { cells: [0; 81], rows: [0; 9], cols: [0; 9], boxes: [0; 9] };
        for (i, &d) in cells.iter().enumerate() {
            if d != 0 { b.place(i, d); }
        }
        b
    }
    fn place(&mut self, i: usize, d: i64) {
        let bit = 1 << d;
        self.cells[i] = d;
        self.rows[i / 9] |= bit;
        self.cols[i % 9] |= bit;
        self.boxes[box_of(i)] |= bit;
    }
    fn clear(&mut self, i: usize) {
        let bit = 1 << self.cells[i];
        self.cells[i] = 0;
        self.rows[i / 9] ^= bit;
        self.cols[i % 9] ^= bit;
        self.boxes[box_of(i)] ^= bit;
    }
    // The digits the cell can still take, as bits 1 to 9.
    fn candidates(&self, i: usize) -> i64 { !(self.rows[i / 9] | self.cols[i % 9] | self.boxes[box_of(i)]) & 1022 }

    fn solve(&mut self, nodes: &mut i64) -> bool {
        *nodes += 1;
        let mut best = 81;
        let mut best_count = 10;
        for i in 0..81 {
            if best_count <= 1 { break; }
            if self.cells[i] == 0 {
                let n = self.candidates(i).count_ones();
                if n < best_count { best = i; best_count = n; }
            }
        }
        if best == 81 { return true; }
        let options = self.candidates(best);
        for d in 1..=9 {
            if options & (1 << d) != 0 {
                self.place(best, d);
                if self.solve(nodes) { return true; }
                self.clear(best);
            }
        }
        false
    }
}

// A solved grid, its digits and rows shuffled, with all but `clues` cells
// blanked.
fn puzzle(rng: &mut Rng, clues: i64) -> [i64; 81] {
    let mut digits = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    for k in (1..9).rev() {
        let j = (rng.next() % (k as i64 + 1)) as usize;
        digits.swap(k, j);
    }
    let mut cells = [0; 81];
    let mut shift = 0;
    for r in 0..9 {
        // The rows of each band of three are turned round by a shift.
        if r % 3 == 0 { shift = (rng.next() % 3) as usize; }
        let row = r / 3 * 3 + (r % 3 + shift) % 3;
        for c in 0..9 { cells[r * 9 + c] = digits[(row % 3 * 3 + row / 3 + c) % 9]; }
    }
    let mut blank = 81 - clues;
    while blank > 0 {
        let i = (rng.next() % 81) as usize;
        if cells[i] != 0 { cells[i] = 0; blank -= 1; }
    }
    cells
}

fn main() {
    let mut rng = Rng { state: 31337 };
    let mut nodes = 0;
    let mut solved = 0;
    let mut checksum: i64 = 0;
    for _ in 0..400 {
        let mut board = Board::new(puzzle(&mut rng, 21));
        if board.solve(&mut nodes) {
            solved += 1;
            for c in 0..9 { checksum = (checksum * 10 + board.cells[c]) % 1000000007; }
        }
    }
    println!("{}", solved);
    println!("{}", nodes);
    println!("{}", checksum);
}
