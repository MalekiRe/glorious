// A TOML reader and writer: a generated lock file of 30,000 packages with
// a workspace's settings (8 MB, in the shape of `Cargo.lock` and
// `Cargo.toml`) is parsed into a document, queried (dependencies resolved
// by name, downloads and ratings summed, checksums folded), written back in
// canonical form, and the written text parsed and written again: the two
// written texts must agree.
use std::collections::HashMap;

struct Rng {
    state: i64,
}
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
    fn below(&mut self, n: i64) -> i64 {
        self.next() % n
    }
}

// ---- The document: nodes in one `Vec`, tables and arrays apart, each
// referring to its members by number.

enum Node {
    Str(String),
    Int(i64),
    Float(String),
    Bool(bool),
    Array(usize),
    Table(usize),
}

// A table's keys in the order they were given; `inline` for `{ .. }`.
struct Table {
    keys: Vec<String>,
    values: Vec<usize>,
    inline: bool,
}
// `of_tables` for one made by `[[..]]` headers.
struct Array {
    items: Vec<usize>,
    of_tables: bool,
}

struct Doc {
    nodes: Vec<Node>,
    tables: Vec<Table>,
    arrays: Vec<Array>,
}

impl Doc {
    fn new() -> Doc {
        let mut d = Doc { nodes: Vec::new(), tables: Vec::new(), arrays: Vec::new() };
        d.new_table(false);
        d
    }
    fn node(&mut self, n: Node) -> usize {
        self.nodes.push(n);
        self.nodes.len() - 1
    }
    // A new table's node.
    fn new_table(&mut self, inline: bool) -> usize {
        self.tables.push(Table { keys: Vec::new(), values: Vec::new(), inline });
        let t = self.tables.len() - 1;
        self.node(Node::Table(t))
    }
    fn new_array(&mut self, of_tables: bool) -> usize {
        self.arrays.push(Array { items: Vec::new(), of_tables });
        let a = self.arrays.len() - 1;
        self.node(Node::Array(a))
    }
    fn table_of(&self, n: usize) -> usize {
        match self.nodes[n] {
            Node::Table(t) => t,
            _ => panic!("not a table"),
        }
    }
    fn find(&self, t: usize, key: &str) -> Option<usize> {
        let tab = &self.tables[t];
        tab.keys.iter().position(|k| k == key).map(|i| tab.values[i])
    }
    fn add(&mut self, t: usize, key: String, value: usize) {
        self.tables[t].keys.push(key);
        self.tables[t].values.push(value);
    }
    // The table under `key` in table `t`, made if there is none; the last of
    // an array of tables.
    fn descend(&mut self, t: usize, key: &str) -> usize {
        match self.find(t, key) {
            Some(n) => match self.nodes[n] {
                Node::Table(u) => u,
                Node::Array(a) => self.table_of(*self.arrays[a].items.last().unwrap()),
                _ => panic!("a key is both a value and a table"),
            },
            None => {
                let n = self.new_table(false);
                self.add(t, key.to_string(), n);
                self.table_of(n)
            }
        }
    }
    fn get(&self, t: usize, key: &str) -> Option<&Node> {
        self.find(t, key).map(|n| &self.nodes[n])
    }
    fn get_str(&self, t: usize, key: &str) -> Option<&str> {
        match self.get(t, key) {
            Some(Node::Str(s)) => Some(s),
            _ => None,
        }
    }
    fn get_int(&self, t: usize, key: &str) -> Option<i64> {
        match self.get(t, key) {
            Some(Node::Int(v)) => Some(*v),
            _ => None,
        }
    }
}

// ---- Reading.

fn is_bare(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}
fn hex_value(b: u8) -> i64 {
    (b as char).to_digit(16).unwrap() as i64
}

struct Parser<'a> {
    text: &'a str,
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }
    fn expect(&mut self, b: u8) {
        if self.peek() == Some(b) {
            self.at += 1;
        } else {
            panic!("unexpected character");
        }
    }
    // Spaces and tabs.
    fn blank(&mut self) {
        while let Some(b' ' | b'\t') = self.peek() {
            self.at += 1;
        }
    }
    fn comment(&mut self) {
        while !matches!(self.peek(), Some(b'\n') | None) {
            self.at += 1;
        }
    }
    // Spaces, line ends and comments.
    fn space(&mut self) {
        loop {
            match self.peek() {
                Some(b' ' | b'\t' | b'\n' | b'\r') => self.at += 1,
                Some(b'#') => self.comment(),
                _ => return,
            }
        }
    }
    // The rest of a line, which may hold a comment.
    fn line_end(&mut self) {
        self.blank();
        if self.peek() == Some(b'#') {
            self.comment();
        }
        if self.peek() == Some(b'\r') {
            self.at += 1;
        }
        match self.peek() {
            Some(b'\n') => self.at += 1,
            None => {}
            _ => panic!("expected the end of the line"),
        }
    }

    fn basic_string(&mut self) -> String {
        self.at += 1;
        let mut out = String::new();
        let mut run = self.at;
        loop {
            match self.peek() {
                Some(b'"') => {
                    out.push_str(&self.text[run..self.at]);
                    self.at += 1;
                    return out;
                }
                Some(b'\\') => {
                    out.push_str(&self.text[run..self.at]);
                    let e = self.bytes[self.at + 1];
                    self.at += 2;
                    if e == b'u' {
                        let mut code = 0;
                        for _ in 0..4 {
                            code = code * 16 + hex_value(self.bytes[self.at]);
                            self.at += 1;
                        }
                        out.push(char::from_u32(code as u32).unwrap());
                    } else {
                        out.push(match e {
                            b'n' => '\n',
                            b't' => '\t',
                            b'r' => '\r',
                            b'"' => '"',
                            b'\\' => '\\',
                            _ => panic!("an unknown escape"),
                        });
                    }
                    run = self.at;
                }
                None | Some(b'\n') => panic!("a string is not closed"),
                _ => self.at += 1,
            }
        }
    }

    fn literal_string(&mut self) -> String {
        self.at += 1;
        let start = self.at;
        while self.peek() != Some(b'\'') {
            if matches!(self.peek(), None | Some(b'\n')) {
                panic!("a string is not closed");
            }
            self.at += 1;
        }
        let s = self.text[start..self.at].to_string();
        self.at += 1;
        s
    }

    fn key(&mut self) -> String {
        match self.peek() {
            Some(b'"') => self.basic_string(),
            Some(b'\'') => self.literal_string(),
            _ => {
                let start = self.at;
                while self.peek().is_some_and(is_bare) {
                    self.at += 1;
                }
                if start == self.at {
                    panic!("a key was expected");
                }
                self.text[start..self.at].to_string()
            }
        }
    }

    // `a.b.c`: at least one key.
    fn dotted_key(&mut self) -> Vec<String> {
        let mut keys = Vec::new();
        self.blank();
        keys.push(self.key());
        self.blank();
        while self.peek() == Some(b'.') {
            self.at += 1;
            self.blank();
            keys.push(self.key());
            self.blank();
        }
        keys
    }

    fn number(&mut self, d: &mut Doc) -> usize {
        let start = self.at;
        let mut float = false;
        loop {
            match self.peek() {
                Some(b'.' | b'e' | b'E') => {
                    float = true;
                    self.at += 1;
                }
                Some(b'0'..=b'9' | b'_' | b'+' | b'-') => self.at += 1,
                _ => break,
            }
        }
        let digits = self.text[start..self.at].replace('_', "");
        if float {
            d.node(Node::Float(digits))
        } else {
            match digits.parse() {
                Ok(v) => d.node(Node::Int(v)),
                Err(_) => panic!("a bad number"),
            }
        }
    }

    fn value(&mut self, d: &mut Doc) -> usize {
        match self.peek() {
            Some(b'"') => {
                let s = self.basic_string();
                d.node(Node::Str(s))
            }
            Some(b'\'') => {
                let s = self.literal_string();
                d.node(Node::Str(s))
            }
            Some(b't') => {
                self.at += 4;
                d.node(Node::Bool(true))
            }
            Some(b'f') => {
                self.at += 5;
                d.node(Node::Bool(false))
            }
            Some(b'[') => {
                self.at += 1;
                let n = d.new_array(false);
                let Node::Array(a) = d.nodes[n] else { unreachable!() };
                self.space();
                while self.peek() != Some(b']') {
                    let item = self.value(d);
                    d.arrays[a].items.push(item);
                    self.space();
                    if self.peek() == Some(b',') {
                        self.at += 1;
                        self.space();
                    }
                }
                self.at += 1;
                n
            }
            Some(b'{') => {
                self.at += 1;
                let n = d.new_table(true);
                let t = d.table_of(n);
                self.blank();
                while self.peek() != Some(b'}') {
                    self.key_value(d, t);
                    self.blank();
                    if self.peek() == Some(b',') {
                        self.at += 1;
                        self.blank();
                    }
                }
                self.at += 1;
                n
            }
            _ => self.number(d),
        }
    }

    // `key = value` into table `t`.
    fn key_value(&mut self, d: &mut Doc, t: usize) {
        let mut keys = self.dotted_key();
        self.expect(b'=');
        self.blank();
        let v = self.value(d);
        let last = keys.pop().unwrap();
        let mut at = t;
        for k in &keys {
            at = d.descend(at, k);
        }
        d.add(at, last, v);
    }

    fn document(&mut self) -> Doc {
        let mut d = Doc::new();
        let mut current = 0;
        self.space();
        while self.peek().is_some() {
            if self.peek() == Some(b'[') {
                self.at += 1;
                let many = self.peek() == Some(b'[');
                if many {
                    self.at += 1;
                }
                let mut keys = self.dotted_key();
                self.expect(b']');
                if many {
                    self.expect(b']');
                }
                let last = keys.pop().unwrap();
                let mut at = 0;
                for k in &keys {
                    at = d.descend(at, k);
                }
                current = if many {
                    let a = match d.find(at, &last) {
                        Some(n) => match d.nodes[n] {
                            Node::Array(a) => a,
                            _ => panic!("not an array of tables"),
                        },
                        None => {
                            let n = d.new_array(true);
                            d.add(at, last, n);
                            let Node::Array(a) = d.nodes[n] else { unreachable!() };
                            a
                        }
                    };
                    let n = d.new_table(false);
                    d.arrays[a].items.push(n);
                    d.table_of(n)
                } else {
                    d.descend(at, &last)
                };
            } else {
                self.key_value(&mut d, current);
            }
            self.line_end();
            self.space();
        }
        d
    }
}

fn parse(text: &str) -> Doc {
    Parser { text, bytes: text.as_bytes(), at: 0 }.document()
}

// ---- Writing, in one form: plain values first, then tables under headers.

fn write_key(key: &str, out: &mut String) {
    if !key.is_empty() && key.bytes().all(is_bare) {
        out.push_str(key);
    } else {
        write_string(key, out);
    }
}

fn hex_digit(v: u8) -> char {
    char::from_digit(v as u32, 16).unwrap()
}

fn write_string(s: &str, out: &mut String) {
    out.push('"');
    let mut run = 0;
    for (i, b) in s.bytes().enumerate() {
        if b == b'"' || b == b'\\' || b < 32 {
            out.push_str(&s[run..i]);
            match b {
                b'"' => out.push_str("\\\""),
                b'\\' => out.push_str("\\\\"),
                b'\n' => out.push_str("\\n"),
                b'\t' => out.push_str("\\t"),
                _ => {
                    out.push_str("\\u00");
                    out.push(hex_digit(b / 16));
                    out.push(hex_digit(b % 16));
                }
            }
            run = i + 1;
        }
    }
    out.push_str(&s[run..]);
    out.push('"');
}

fn write_value(d: &Doc, n: usize, out: &mut String) {
    match &d.nodes[n] {
        Node::Str(s) => write_string(s, out),
        Node::Int(v) => out.push_str(&v.to_string()),
        Node::Float(text) => out.push_str(text),
        Node::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Node::Array(a) => {
            out.push('[');
            for (i, &item) in d.arrays[*a].items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_value(d, item, out);
            }
            out.push(']');
        }
        Node::Table(t) => {
            let tab = &d.tables[*t];
            if tab.keys.is_empty() {
                out.push_str("{}");
            } else {
                out.push_str("{ ");
                for (i, (k, &v)) in tab.keys.iter().zip(&tab.values).enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_key(k, out);
                    out.push_str(" = ");
                    write_value(d, v, out);
                }
                out.push_str(" }");
            }
        }
    }
}

// Whether a member is written under a header of its own: 1 for a table,
// 2 for an array of tables, 0 otherwise.
fn header_kind(d: &Doc, n: usize) -> u8 {
    match d.nodes[n] {
        Node::Table(t) if !d.tables[t].inline => 1,
        Node::Array(a) if d.arrays[a].of_tables => 2,
        _ => 0,
    }
}

fn write_table(d: &Doc, t: usize, path: &str, out: &mut String) {
    let tab = &d.tables[t];
    for (k, &v) in tab.keys.iter().zip(&tab.values) {
        if header_kind(d, v) == 0 {
            write_key(k, out);
            out.push_str(" = ");
            write_value(d, v, out);
            out.push('\n');
        }
    }
    for (k, &v) in tab.keys.iter().zip(&tab.values) {
        let kind = header_kind(d, v);
        if kind == 0 {
            continue;
        }
        let mut inner = String::from(path);
        if !path.is_empty() {
            inner.push('.');
        }
        write_key(k, &mut inner);
        if kind == 1 {
            out.push_str("\n[");
            out.push_str(&inner);
            out.push_str("]\n");
            write_table(d, d.table_of(v), &inner, out);
        } else {
            let Node::Array(a) = d.nodes[v] else { unreachable!() };
            for &item in &d.arrays[a].items {
                out.push_str("\n[[");
                out.push_str(&inner);
                out.push_str("]]\n");
                write_table(d, d.table_of(item), &inner, out);
            }
        }
    }
}

fn write(d: &Doc) -> String {
    let mut out = String::new();
    write_table(d, 0, "", &mut out);
    out
}

// ---- The input.

fn generate(rng: &mut Rng, packages: i64) -> String {
    use std::fmt::Write;
    let mut out = String::from("# A lock file, with the workspace's settings.\nversion = 3\ntitle = \"the \\\"generated\\\" workspace\"\n\n");
    out.push_str("[workspace]\nmembers = [\n");
    for m in 0..12 {
        write!(out, "    \"crates/part-{}\", # member\n", m).unwrap();
    }
    out.push_str("]\nresolver = '2'\n\n[profile.release]\nopt-level = 3\nlto = \"fat\"\ncodegen-units = 1\ndebug = false\nbuild-override.opt-level = 0\n");
    for i in 0..packages {
        let (a, b, c) = (rng.below(4), rng.below(40), rng.below(12));
        write!(out, "\n[[package]]\nname = \"pkg-{}\"\nversion = \"{}.{}.{}\"\n", i, a, b, c).unwrap();
        if i % 10 != 0 {
            out.push_str("source = \"registry+https://github.com/rust-lang/crates.io-index\"\n");
        }
        out.push_str("checksum = \"");
        for _ in 0..64 {
            out.push(hex_digit(rng.below(16) as u8));
        }
        out.push_str("\"\n");
        if i % 7 == 0 {
            out.push_str("description = \"Fast \\\"zero-copy\\\" parsing\\tof d\\u00e9j\\u00e0-vu data\\n\"\n");
        } else {
            write!(out, "description = 'Plain description of pkg-{}'\n", i).unwrap();
        }
        let deps = if i == 0 { 0 } else { rng.below(7) };
        if deps > 0 {
            out.push_str("dependencies = [\n");
            for _ in 0..deps {
                let r = rng.below(100);
                if r < 3 {
                    write!(out, " \"ext-{}\",\n", rng.below(50)).unwrap();
                } else {
                    write!(out, " \"pkg-{}", rng.below(i)).unwrap();
                    if r < 20 {
                        write!(out, " 1.{}.0", rng.below(9)).unwrap();
                    }
                    out.push_str("\",\n");
                }
            }
            out.push_str("]\n");
        }
        let rating = rng.below(500);
        let high = rng.below(1000);
        let low = rng.below(1000);
        write!(out, "metadata = {{ downloads = {}_{:03}, rating = {}.{:02}, yanked = {} }}\n",
            high, low, rating / 100, rating % 100, rng.below(50) == 0).unwrap();
    }
    for b in 0..40 {
        write!(out, "\n[[bin]]\nname = \"tool-{}\"\npath = \"src/bin/tool_{}.rs\"\nrequired-features = [\"cli\", \"net\"]\n", b, b).unwrap();
    }
    out
}

// ---- What the document says.

fn hex_prefix(s: &str) -> i64 {
    i64::from_str_radix(&s[..15], 16).unwrap()
}

fn summarise(d: &Doc) {
    let packages = match d.get(0, "package") {
        Some(Node::Array(a)) => &d.arrays[*a].items,
        _ => panic!("no packages"),
    };
    let mut index: HashMap<&str, usize> = HashMap::new();
    for (i, &p) in packages.iter().enumerate() {
        if let Some(name) = d.get_str(d.table_of(p), "name") {
            index.insert(name, i);
        }
    }
    let mut used = vec![0i64; packages.len()];
    let (mut edges, mut unresolved, mut downloads, mut rating, mut yanked) = (0, 0, 0, 0, 0);
    let (mut checksum, mut described, mut registry) = (0i64, 0, 0);
    for &p in packages {
        let t = d.table_of(p);
        if let Some(Node::Array(a)) = d.get(t, "dependencies") {
            for &dep in &d.arrays[*a].items {
                if let Node::Str(dep) = &d.nodes[dep] {
                    let name = dep.split_once(' ').map_or(dep.as_str(), |(n, _)| n);
                    edges += 1;
                    match index.get(name) {
                        Some(&k) => used[k] += 1,
                        None => unresolved += 1,
                    }
                }
            }
        }
        if let Some(Node::Table(m)) = d.get(t, "metadata") {
            downloads += d.get_int(*m, "downloads").unwrap();
            if let Some(Node::Float(text)) = d.get(*m, "rating") {
                if let Some((whole, frac)) = text.split_once('.') {
                    rating += whole.parse::<i64>().unwrap() * 100 + frac.parse::<i64>().unwrap();
                }
            }
            if let Some(Node::Bool(true)) = d.get(*m, "yanked") {
                yanked += 1;
            }
        }
        if let Some(c) = d.get_str(t, "checksum") {
            checksum ^= hex_prefix(c);
        }
        if let Some(s) = d.get_str(t, "description") {
            described += s.len();
        }
        if d.get_str(t, "source").is_some() {
            registry += 1;
        }
    }
    let mut most = 0;
    for k in 1..used.len() {
        if used[k] > used[most] {
            most = k;
        }
    }
    let release = d.table_of(d.find(d.table_of(d.find(0, "profile").unwrap()), "release").unwrap());
    let opt = d.get_int(release, "opt-level").unwrap() * 10
        + d.get_int(d.table_of(d.find(release, "build-override").unwrap()), "opt-level").unwrap();
    println!("{} packages, {} from the registry, {} dependencies, {} unresolved", packages.len(), registry, edges, unresolved);
    println!("most used: {} by {}", d.get_str(d.table_of(packages[most]), "name").unwrap(), used[most]);
    println!("downloads {}, rating {}, yanked {}, described {}, checksum {}, opt {}", downloads, rating, yanked, described, checksum, opt);
}

fn main() {
    let mut rng = Rng { state: 1234 };
    let text = generate(&mut rng, 30000);
    println!("{}", text.len());
    let mut agree = 0;
    for _ in 0..2 {
        let doc = parse(&text);
        summarise(&doc);
        let once = write(&doc);
        let again = write(&parse(&once));
        if once == again {
            agree += 1;
        }
        println!("{}", once.len());
    }
    println!("{}", agree);
}
