// Streaming CSV parser and multi-column group-by aggregation: generates 600,000
// sales records (`region,category,qty,price,discount`), parses them line by line
// without per-row Vec allocations, aggregates per-group statistics in a
// HashMap<String, Stats>, sorts keys lexicographically, and prints a checksum.
use std::collections::HashMap;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
}

struct Stats {
    count: i64,
    qty: i64,
    revenue: f64,
    min_price: f64,
    max_price: f64,
}

fn push_int(out: &mut String, mut n: i64) {
    if n == 0 {
        out.push('0');
    } else {
        let mut buf = [0u8; 20];
        let mut len = 0;
        while n > 0 {
            buf[len] = (48 + n % 10) as u8;
            n /= 10;
            len += 1;
        }
        while len > 0 {
            len -= 1;
            out.push(buf[len] as char);
        }
    }
}

fn push_cents(out: &mut String, cents: i64) {
    push_int(out, cents / 100);
    out.push('.');
    let frac = cents % 100;
    out.push((48 + frac / 10) as u8 as char);
    out.push((48 + frac % 10) as u8 as char);
}

fn generate_csv(rng: &mut Rng, rows: i64) -> String {
    let mut out = String::with_capacity((rows * 34) as usize);
    let regions = ["us-east", "us-west", "eu-west", "eu-cent", "ap-east", "ap-south", "sa-east", "ca-cent", "af-south", "me-cent", "oc-east", "uk-lon"];
    let cats = ["books", "elec", "home", "toys", "sport", "food", "auto", "music", "tools", "cloth", "health", "garden", "office", "pet", "baby", "art"];
    out.push_str("region,category,qty,price,discount\n");
    for _ in 0..rows {
        out.push_str(regions[(rng.next() % 12) as usize]);
        out.push('-');
        push_int(&mut out, rng.next() % 5);
        out.push(',');
        out.push_str(cats[(rng.next() % 16) as usize]);
        out.push(',');
        push_int(&mut out, 1 + rng.next() % 25);
        out.push(',');
        push_cents(&mut out, 199 + rng.next() % 50000);
        out.push(',');
        push_cents(&mut out, rng.next() % 35);
        out.push('\n');
    }
    out
}

#[inline]
fn parse_i64_slice(bytes: &[u8], from: usize, to: usize) -> i64 {
    let mut val: i64 = 0;
    for &b in &bytes[from..to] {
        val = val * 10 + (b as i64 - 48);
    }
    val
}

#[inline]
fn parse_f64_slice(bytes: &[u8], from: usize, to: usize) -> f64 {
    let mut whole: i64 = 0;
    let mut frac: i64 = 0;
    let mut div = 1.0;
    let mut seen_dot = false;
    for &b in &bytes[from..to] {
        if b == b'.' {
            seen_dot = true;
        } else {
            let d = b as i64 - 48;
            if seen_dot {
                frac = frac * 10 + d;
                div *= 10.0;
            } else {
                whole = whole * 10 + d;
            }
        }
    }
    whole as f64 + frac as f64 / div
}

#[inline]
fn next_delim(bytes: &[u8], mut i: usize, end: usize, delim: u8) -> usize {
    while i < end && bytes[i] != delim { i += 1; }
    i
}

fn main() {
    let mut rng = Rng { state: 2025 };
    let csv = generate_csv(&mut rng, 600000);
    let text = csv.as_str();
    let bytes = text.as_bytes();
    let n = bytes.len();

    let mut groups: HashMap<String, Stats> = HashMap::new();
    let mut rows: i64 = 0;

    let mut pos = next_delim(bytes, 0, n, b'\n');
    if pos < n { pos += 1; }

    let mut key_buf = String::with_capacity(32);

    while pos < n {
        let line_end = next_delim(bytes, pos, n, b'\n');
        if line_end > pos {
            let c1 = next_delim(bytes, pos, line_end, b',');
            let c2 = next_delim(bytes, c1 + 1, line_end, b',');
            let c3 = next_delim(bytes, c2 + 1, line_end, b',');
            let c4 = next_delim(bytes, c3 + 1, line_end, b',');

            let region = &text[pos..c1];
            let cat = &text[c1 + 1..c2];
            let qty = parse_i64_slice(bytes, c2 + 1, c3);
            let price = parse_f64_slice(bytes, c3 + 1, c4);
            let disc = parse_f64_slice(bytes, c4 + 1, line_end);
            let rev = (qty as f64) * price * (1.0 - disc);

            key_buf.clear();
            key_buf.push_str(region);
            key_buf.push(':');
            key_buf.push_str(cat);

            if let Some(st) = groups.get_mut(&key_buf) {
                st.count += 1;
                st.qty += qty;
                st.revenue += rev;
                if price < st.min_price { st.min_price = price; }
                if price > st.max_price { st.max_price = price; }
            } else {
                groups.insert(key_buf.clone(), Stats {
                    count: 1,
                    qty,
                    revenue: rev,
                    min_price: price,
                    max_price: price,
                });
            }
            rows += 1;
        }
        pos = if line_end < n { line_end + 1 } else { n };
    }

    let mut entries: Vec<(String, Stats)> = groups.into_iter().collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut checksum: i64 = 0;
    let mut total_rev = 0.0;
    for (_, st) in &entries {
        total_rev += st.revenue;
        let r_cents = (st.revenue * 100.0 + 0.5) as i64;
        let mn = (st.min_price * 100.0 + 0.5) as i64;
        let mx = (st.max_price * 100.0 + 0.5) as i64;
        checksum = (checksum * 31 + st.count * 7 + st.qty * 13 + r_cents + mn + mx) & 1099511627775;
    }

    println!("{}", rows);
    println!("{}", entries.len());
    println!("{}", (total_rev * 100.0 + 0.5) as i64);
    println!("{}", checksum);
}
