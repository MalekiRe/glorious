use std::collections::HashMap;
fn main() {
    let mut words: Vec<String> = Vec::new();
    let mut seed: i64 = 12345;
    for _ in 0..1000000 {
        seed = (seed * 1103515245 + 12345) & 2147483647;
        let len = 1 + seed % 5;
        let mut w = String::new();
        let mut s = seed / 5;
        for _ in 0..len { w.push((97 + (s % 8)) as u8 as char); s /= 8; }
        words.push(w);
    }
    let mut counts: HashMap<&str, i64> = HashMap::new();
    for w in &words { *counts.entry(w.as_str()).or_insert(0) += 1; }
    let mut total: i64 = 0;
    for (k, c) in &counts { total += c * c * k.len() as i64; }
    println!("{}", total);
}
