// Thompson NFA regex engine: compiles regex ASTs (literals, character ranges,
// wildcards, concatenation, alternation, Kleene star, plus, optional) to NFA
// bytecode and runs linear-time lockstep state-set simulation over a generated
// corpus of structured log lines.

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
}

enum Regex {
    Lit(u8),
    Range(u8, u8),
    Any,
    Seq(Box<Regex>, Box<Regex>),
    Alt(Box<Regex>, Box<Regex>),
    Star(Box<Regex>),
    Plus(Box<Regex>),
    Opt(Box<Regex>),
}

enum Inst {
    Byte(u8, usize),
    Range(u8, u8, usize),
    Any(usize),
    Split(usize, usize),
    Match,
}

struct Nfa {
    insts: Vec<Inst>,
    start: usize,
}

fn emit(insts: &mut Vec<Inst>, inst: Inst) -> usize {
    let idx = insts.len();
    insts.push(inst);
    idx
}

fn compile_into(r: &Regex, insts: &mut Vec<Inst>, out: usize) -> usize {
    match r {
        Regex::Lit(b) => emit(insts, Inst::Byte(*b, out)),
        Regex::Range(lo, hi) => emit(insts, Inst::Range(*lo, *hi, out)),
        Regex::Any => emit(insts, Inst::Any(out)),
        Regex::Seq(a, b) => {
            let b_start = compile_into(b, insts, out);
            compile_into(a, insts, b_start)
        }
        Regex::Alt(a, b) => {
            let a_start = compile_into(a, insts, out);
            let b_start = compile_into(b, insts, out);
            emit(insts, Inst::Split(a_start, b_start))
        }
        Regex::Opt(a) => {
            let a_start = compile_into(a, insts, out);
            emit(insts, Inst::Split(a_start, out))
        }
        Regex::Star(a) => {
            let split_idx = emit(insts, Inst::Split(0, out));
            let a_start = compile_into(a, insts, split_idx);
            insts[split_idx] = Inst::Split(a_start, out);
            split_idx
        }
        Regex::Plus(a) => {
            let split_idx = emit(insts, Inst::Split(0, out));
            let a_start = compile_into(a, insts, split_idx);
            insts[split_idx] = Inst::Split(a_start, out);
            a_start
        }
    }
}

fn compile(r: &Regex) -> Nfa {
    let mut insts = Vec::new();
    let m = emit(&mut insts, Inst::Match);
    let start = compile_into(r, &mut insts, m);
    Nfa { insts, start }
}

struct Sim {
    curr: Vec<usize>,
    next: Vec<usize>,
    stack: Vec<usize>,
    seen: Vec<u32>,
    gen: u32,
}

impl Sim {
    fn new(max_states: usize) -> Sim {
        Sim {
            curr: Vec::with_capacity(max_states),
            next: Vec::with_capacity(max_states),
            stack: Vec::with_capacity(max_states),
            seen: vec![0u32; max_states],
            gen: 0,
        }
    }

    fn add_state(&mut self, insts: &[Inst], start_s: usize, to_next: bool) {
        self.stack.push(start_s);
        while let Some(s) = self.stack.pop() {
            if self.seen[s] != self.gen {
                self.seen[s] = self.gen;
                match insts[s] {
                    Inst::Split(a, b) => {
                        self.stack.push(b);
                        self.stack.push(a);
                    }
                    _ => {
                        if to_next { self.next.push(s); } else { self.curr.push(s); }
                    }
                }
            }
        }
    }

    fn find_end(&mut self, nfa: &Nfa, bytes: &[u8], from: usize, to: usize) -> usize {
        self.curr.clear();
        self.next.clear();
        self.gen += 1;
        self.add_state(&nfa.insts, nfa.start, false);

        let mut matched: usize = 0;
        let mut i = from;
        while i < to && matched == 0 {
            let b = bytes[i];
            self.gen += 1;
            self.next.clear();
            for k in 0..self.curr.len() {
                let s = self.curr[k];
                match nfa.insts[s] {
                    Inst::Byte(c, out) => {
                        if b == c { self.add_state(&nfa.insts, out, true); }
                    }
                    Inst::Range(lo, hi, out) => {
                        if b >= lo && b <= hi { self.add_state(&nfa.insts, out, true); }
                    }
                    Inst::Any(out) => {
                        self.add_state(&nfa.insts, out, true);
                    }
                    Inst::Match => matched = i - from + 1,
                    _ => {}
                }
            }
            if matched == 0 {
                self.add_state(&nfa.insts, nfa.start, true);
                self.curr.clear();
                self.curr.extend_from_slice(&self.next);
            }
            i += 1;
        }
        if matched == 0 {
            for &s in &self.curr {
                if let Inst::Match = nfa.insts[s] {
                    matched = to - from + 1;
                    break;
                }
            }
        }
        matched
    }
}

fn seq(a: Regex, b: Regex) -> Regex { Regex::Seq(Box::new(a), Box::new(b)) }
fn alt(a: Regex, b: Regex) -> Regex { Regex::Alt(Box::new(a), Box::new(b)) }
fn star(a: Regex) -> Regex { Regex::Star(Box::new(a)) }
fn plus(a: Regex) -> Regex { Regex::Plus(Box::new(a)) }
fn opt(a: Regex) -> Regex { Regex::Opt(Box::new(a)) }

fn lit_str(s: &str) -> Regex {
    let b = s.as_bytes();
    let mut r = Regex::Lit(b[0]);
    for &c in &b[1..] {
        r = seq(r, Regex::Lit(c));
    }
    r
}

fn digits() -> Regex { plus(Regex::Range(b'0', b'9')) }
fn lowers() -> Regex { plus(Regex::Range(b'a', b'z')) }
fn alnum() -> Regex { alt(Regex::Range(b'a', b'z'), Regex::Range(b'0', b'9')) }
fn hex_digit() -> Regex { alt(Regex::Range(b'0', b'9'), Regex::Range(b'a', b'f')) }

fn build_patterns() -> Vec<Nfa> {
    let mut out = Vec::new();
    let p1 = seq(
        seq(digits(), seq(Regex::Lit(b'-'), digits())),
        seq(
            Regex::Lit(b' '),
            seq(
                alt(lit_str("ERR"), lit_str("WARN")),
                seq(Regex::Lit(b' '), seq(lowers(), seq(Regex::Lit(b'_'), digits()))),
            ),
        ),
    );
    out.push(compile(&p1));

    let p2 = seq(
        seq(Regex::Range(b'a', b'z'), plus(alnum())),
        seq(
            Regex::Lit(b'@'),
            seq(
                lowers(),
                seq(
                    Regex::Lit(b'.'),
                    alt(lit_str("com"), alt(lit_str("org"), lit_str("net"))),
                ),
            ),
        ),
    );
    out.push(compile(&p2));

    let p3 = alt(
        seq(lit_str("0x"), plus(hex_digit())),
        seq(
            Regex::Lit(b'v'),
            seq(
                digits(),
                seq(Regex::Lit(b'.'), seq(digits(), seq(Regex::Lit(b'.'), digits()))),
            ),
        ),
    );
    out.push(compile(&p3));

    let p4 = seq(
        plus(alt(lit_str("ab"), lit_str("cd"))),
        seq(
            alt(
                seq(Regex::Lit(b'e'), seq(opt(Regex::Lit(b'f')), Regex::Lit(b'g'))),
                seq(Regex::Lit(b'h'), seq(star(Regex::Lit(b'i')), Regex::Lit(b'j'))),
            ),
            digits(),
        ),
    );
    out.push(compile(&p4));

    let p5 = seq(
        Regex::Lit(b'/'),
        seq(
            lowers(),
            seq(
                Regex::Lit(b'/'),
                seq(
                    star(seq(plus(alnum()), Regex::Lit(b'/'))),
                    seq(
                        seq(lowers(), Regex::Any),
                        seq(
                            Regex::Lit(b'.'),
                            alt(lit_str("rs"), alt(lit_str("gl"), lit_str("txt"))),
                        ),
                    ),
                ),
            ),
        ),
    );
    out.push(compile(&p5));
    out
}

fn push_digits(dst: &mut Vec<u8>, mut n: i64) {
    if n == 0 {
        dst.push(b'0');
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
            dst.push(buf[len]);
        }
    }
}

fn generate_corpus(rng: &mut Rng, lines: usize) -> (Vec<u8>, Vec<usize>) {
    let mut text = Vec::with_capacity(lines * 56);
    let mut offsets = Vec::with_capacity(lines + 1);
    offsets.push(0);
    let levels = ["INFO", "ERR", "WARN", "DBG"];
    let tlds = ["com", "org", "net", "io"];
    let exts = ["rs", "gl", "txt", "md"];
    for _ in 0..lines {
        let kind = rng.next() % 6;
        if kind == 0 {
            push_digits(&mut text, 100 + rng.next() % 900);
            text.push(b'-');
            push_digits(&mut text, 10 + rng.next() % 90);
            text.push(b' ');
            text.extend_from_slice(levels[(rng.next() % 4) as usize].as_bytes());
            text.push(b' ');
            let wlen = 3 + rng.next() % 6;
            for _ in 0..wlen { text.push((97 + rng.next() % 26) as u8); }
            text.push(b'_');
            push_digits(&mut text, rng.next() % 9999);
        } else if kind == 1 {
            text.extend_from_slice(b"user ");
            let wlen = 4 + rng.next() % 6;
            for _ in 0..wlen { text.push((97 + rng.next() % 26) as u8); }
            push_digits(&mut text, rng.next() % 99);
            text.push(b'@');
            let dlen = 3 + rng.next() % 5;
            for _ in 0..dlen { text.push((97 + rng.next() % 26) as u8); }
            text.push(b'.');
            text.extend_from_slice(tlds[(rng.next() % 4) as usize].as_bytes());
            text.extend_from_slice(b" active");
        } else if kind == 2 {
            text.extend_from_slice(b"tok=");
            if rng.next() % 2 == 0 {
                text.extend_from_slice(b"0x");
                let hlen = 4 + rng.next() % 6;
                for _ in 0..hlen {
                    let v = rng.next() % 16;
                    text.push((if v < 10 { 48 + v } else { 87 + v }) as u8);
                }
            } else {
                text.push(b'v');
                push_digits(&mut text, rng.next() % 12);
                text.push(b'.');
                push_digits(&mut text, rng.next() % 30);
                text.push(b'.');
                push_digits(&mut text, rng.next() % 99);
            }
            text.extend_from_slice(b" ok");
        } else if kind == 3 {
            text.extend_from_slice(b"sig:");
            let reps = 1 + rng.next() % 4;
            for _ in 0..reps {
                if rng.next() % 2 == 0 { text.extend_from_slice(b"ab"); }
                else { text.extend_from_slice(b"cd"); }
            }
            let mid = rng.next() % 3;
            if mid == 0 { text.extend_from_slice(b"efg"); }
            else if mid == 1 { text.extend_from_slice(b"hiiij"); }
            else { text.extend_from_slice(b"xyz"); }
            push_digits(&mut text, 10 + rng.next() % 900);
        } else if kind == 4 {
            text.extend_from_slice(b"open /src/");
            let depth = rng.next() % 3;
            for _ in 0..depth {
                text.extend_from_slice(b"mod");
                push_digits(&mut text, rng.next() % 9);
                text.push(b'/');
            }
            text.extend_from_slice(b"file.");
            text.extend_from_slice(exts[(rng.next() % 4) as usize].as_bytes());
        } else {
            let len = 24 + rng.next() % 32;
            for _ in 0..len { text.push((97 + rng.next() % 26) as u8); }
        }
        offsets.push(text.len());
    }
    (text, offsets)
}

fn main() {
    let mut rng = Rng { state: 2026 };
    let patterns = build_patterns();
    let max_states = patterns.iter().map(|p| p.insts.len()).max().unwrap_or(0);
    let (corpus, offsets) = generate_corpus(&mut rng, 40000);
    let mut sim = Sim::new(max_states);

    let mut total_matches: i64 = 0;
    let mut checksum: i64 = 0;
    let num_lines = offsets.len() - 1;
    for (p, nfa) in patterns.iter().enumerate() {
        for l in 0..num_lines {
            let end = sim.find_end(nfa, &corpus, offsets[l], offsets[l + 1]);
            if end > 0 {
                total_matches += 1;
                checksum = (checksum * 31 + (p as i64 + 1) * 1000 + end as i64) & 1099511627775;
            }
        }
    }
    println!("{}", corpus.len());
    println!("{}", total_matches);
    println!("{}", checksum);
}
