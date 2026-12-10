fn main() {
    let n = std::hint::black_box(5000000i64);
    let mut v: Vec<i64> = Vec::new();
    let mut i = 0; while i < n { v.push(i % 1000); i += 1; }
    let mut total = 0i64;
    for _ in 0..10 { let mut j = 0; while j < v.len() { total += v[j]; j += 1; } }
    println!("{}", total);
}
