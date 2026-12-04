// A ledger: a generated CSV file of half a million transactions is parsed
// line by line, the balances of the accounts kept in a hash map, and a
// report written of the accounts with the largest balances.
use std::collections::HashMap;
use std::fmt::Write;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 { self.state = (self.state * 1103515245 + 12345) & 2147483647; self.state / 16 }
}

fn generate(rng: &mut Rng, lines: i64) -> String {
    let kinds = ["deposit", "withdrawal", "fee", "interest"];
    let mut out = String::from("id,account,kind,amount\n");
    for i in 0..lines {
        let account = rng.next() % 5000;
        let kind = kinds[(rng.next() % 4) as usize];
        let cents = rng.next() % 100000;
        writeln!(out, "{},acct-{},{},{}.{:02}", i, account, kind, cents / 100, cents % 100).unwrap();
    }
    out
}

struct Account { balance: i64, transactions: i64 }

// `123.45` as cents.
fn parse_cents(text: &str) -> Option<i64> {
    let (whole, cents) = text.split_once('.')?;
    Some(whole.parse::<i64>().ok()? * 100 + cents.parse::<i64>().ok()?)
}

fn money(cents: i64) -> String {
    let sign = if cents < 0 { "-" } else { "" };
    format!("{}{}.{:02}", sign, cents.abs() / 100, cents.abs() % 100)
}

fn main() {
    let mut rng = Rng { state: 777 };
    let text = generate(&mut rng, 500000);

    let mut accounts: HashMap<&str, Account> = HashMap::new();
    let mut bad = 0;
    for line in text.lines().skip(1) {
        let fields: Vec<&str> = line.split(',').collect();
        match parse_cents(fields[3]) {
            Some(cents) => {
                let delta = match fields[2] {
                    "deposit" => cents,
                    "interest" => cents / 10,
                    "withdrawal" => -cents,
                    "fee" => -(cents / 50),
                    _ => 0,
                };
                let a = accounts.entry(fields[1]).or_insert(Account { balance: 0, transactions: 0 });
                a.balance += delta;
                a.transactions += 1;
            }
            None => bad += 1,
        }
    }

    let mut ranked: Vec<(&str, Account)> = accounts.into_iter().collect();
    ranked.sort_by(|a, b| b.1.balance.cmp(&a.1.balance).then(a.0.cmp(b.0)));
    for (name, a) in &ranked[..5] {
        println!("{}: {} in {}", name, money(a.balance), a.transactions);
    }
    let total: i64 = ranked.iter().map(|(_, a)| a.balance).sum();
    println!("{}", money(total));
    println!("{}", bad);
    println!("{}", ranked.len());
}
