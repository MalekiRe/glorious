// Dense linear algebra in f64: two generated matrices multiplied, the
// product factored as LU with partial pivoting, and a system solved with the
// factors; checksums of the product and of the solution's error.

struct Matrix { n: usize, data: Vec<f64> }

impl Matrix {
    fn zero(n: usize) -> Matrix { Matrix { n, data: vec![0.0; n * n] } }
    fn get(&self, i: usize, j: usize) -> f64 { self.data[i * self.n + j] }
    fn set(&mut self, i: usize, j: usize, x: f64) { self.data[i * self.n + j] = x; }
}

struct Rng { state: i64 }
impl Rng {
    // A number between -1 and 1.
    fn unit(&mut self) -> f64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        (self.state / 64 % 2001 - 1000) as f64 / 1000.0
    }
}

fn random_matrix(n: usize, rng: &mut Rng) -> Matrix {
    let mut m = Matrix::zero(n);
    for x in m.data.iter_mut() { *x = rng.unit(); }
    m
}

fn multiply(a: &Matrix, b: &Matrix) -> Matrix {
    let n = a.n;
    let mut c = Matrix::zero(n);
    for i in 0..n {
        for k in 0..n {
            let aik = a.get(i, k);
            for j in 0..n {
                c.data[i * n + j] += aik * b.data[k * n + j];
            }
        }
    }
    c
}

// The factors, in place: L below the diagonal (its own diagonal ones), U on
// and above it; and the row each row came from.
fn lu(m: &mut Matrix) -> Vec<usize> {
    let n = m.n;
    let mut perm: Vec<usize> = (0..n).collect();
    for k in 0..n {
        let mut p = k;
        let mut best = m.get(k, k).abs();
        for r in k + 1..n {
            let x = m.get(r, k).abs();
            if x > best { best = x; p = r; }
        }
        if p != k {
            for j in 0..n { m.data.swap(k * n + j, p * n + j); }
            perm.swap(k, p);
        }
        let pivot = m.get(k, k);
        for r in k + 1..n {
            let f = m.get(r, k) / pivot;
            m.set(r, k, f);
            for j in k + 1..n {
                m.data[r * n + j] -= f * m.data[k * n + j];
            }
        }
    }
    perm
}

fn solve(f: &Matrix, perm: &[usize], b: &[f64]) -> Vec<f64> {
    let n = f.n;
    let mut x: Vec<f64> = Vec::with_capacity(n);
    for i in 0..n {
        let mut s = b[perm[i]];
        for j in 0..i { s -= f.get(i, j) * x[j]; }
        x.push(s);
    }
    for i in (0..n).rev() {
        let mut s = x[i];
        for j in i + 1..n { s -= f.get(i, j) * x[j]; }
        x[i] = s / f.get(i, i);
    }
    x
}

fn main() {
    let n = 800;
    let mut rng = Rng { state: 1 };
    let a = random_matrix(n, &mut rng);
    let b = random_matrix(n, &mut rng);
    let mut c = multiply(&a, &b);

    let trace: f64 = (0..n).map(|i| c.get(i, i)).fold(0.0, |s, x| s + x);
    // The right-hand side whose solution is all ones.
    let rhs: Vec<f64> = (0..n).map(|i| (0..n).fold(0.0, |s, j| s + c.get(i, j))).collect();

    let perm = lu(&mut c);
    let x = solve(&c, &perm, &rhs);
    let error = x.iter().fold(0.0, |s, xi| s + (xi - 1.0).abs());
    let moved = perm.iter().enumerate().filter(|&(i, &p)| p != i).count();

    println!("{}", (trace * 1000000.0) as i64);
    println!("{}", moved);
    println!("{}", error < 0.000001);
    println!("{}", (error * 1000000000000000.0) as i64);
}
