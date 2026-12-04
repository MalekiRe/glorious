// A text processing pipeline: a generated text of three million words is
// split into words, stripped of punctuation and lowercased; the words are
// counted, sorted by count (and then alphabetically) and the top ten shown.
use std::collections::HashMap;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 { self.state = (self.state * 1103515245 + 12345) & 2147483647; self.state / 16 }
}

fn vocabulary(rng: &mut Rng, n: usize) -> Vec<String> {
    (0..n).map(|_| {
        let len = 2 + rng.next() % 8;
        (0..len).map(|_| (b'a' + (rng.next() % 26) as u8) as char).collect()
    }).collect()
}

fn generate(rng: &mut Rng, words: &[String], count: i64) -> String {
    let mut text = String::new();
    let n = words.len() as i64;
    for _ in 0..count {
        // Some words are far more common than others.
        let w = words[(rng.next() % (1 + rng.next() % n)) as usize].as_str();
        let style = rng.next() % 20;
        if style == 0 {
            text.push_str(&w.to_uppercase());
        } else if style < 3 {
            text.push(w.as_bytes()[0].to_ascii_uppercase() as char);
            text.push_str(&w[1..]);
        } else {
            text.push_str(w);
        }
        match rng.next() % 16 {
            0 => text.push_str(". "),
            1 => text.push_str(", "),
            2 => text.push('\n'),
            _ => text.push(' '),
        }
    }
    text
}

fn main() {
    let mut rng = Rng { state: 2024 };
    let words = vocabulary(&mut rng, 20000);
    let text = generate(&mut rng, &words, 3000000);

    let mut counts: HashMap<String, i64> = HashMap::new();
    let mut total = 0;
    for piece in text.split_whitespace() {
        let w = piece.trim_matches(|c: char| !c.is_ascii_alphabetic());
        if !w.is_empty() {
            *counts.entry(w.to_lowercase()).or_insert(0) += 1;
            total += 1;
        }
    }

    let mut ranked: Vec<(String, i64)> = counts.into_iter().collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    println!("{}", total);
    for (w, c) in &ranked[..10] {
        println!("{} {}", w, c);
    }
    println!("{}", ranked.len());
}
