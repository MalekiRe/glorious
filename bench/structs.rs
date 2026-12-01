struct P { x: i64, y: i64 }
fn step(p: P, k: i64) -> P { P { x: p.y + k, y: (p.x * 3 + k) % 1000003 } }
fn main() {
    let n = std::hint::black_box(20000000i64);
    let mut p = P { x: 1, y: 2 };
    for i in 0..n { p = step(p, i % 13); }
    println!("{}", p.x + p.y);
}
