use std::collections::HashMap;
fn main() {
    let n = std::hint::black_box(200000i64);
    let mut m = HashMap::new();
    for i in 0..n { m.insert(i * 7, i); }
    let mut total = 0i64;
    for j in 0..2 * n { if let Some(v) = m.get(&j) { total += *v; } }
    println!("{}", total);
}
