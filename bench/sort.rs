fn main() {
    let n = std::hint::black_box(1000000);
    let mut v: Vec<i64> = Vec::new();
    let mut seed: i64 = 12345;
    for _ in 0..n { seed = (seed * 1103515245 + 12345) % 2147483648; v.push(seed); }
    v.sort();
    println!("{}", v[0] + v[500000] + v[999999]);
}
