// A JSON round trip: a generated document of user records is written as
// text, read back, summarised and written again; the two texts must agree.
// The parser and writer are written here (no crates), in the shape of
// Glorious's `std::json`: a number is kept as its text, an object as its
// members in order.

enum Json { Null, Bool(bool), Number(String), Text(String), Array(Vec<Json>), Object(Vec<(String, Json)>) }

struct JsonError { at: usize, what: &'static str }

impl Json {
    fn parse(text: &str) -> Result<Json, JsonError> {
        let mut p = Parser { bytes: text.as_bytes(), at: 0 };
        p.space();
        let v = p.value()?;
        p.space();
        if p.at < p.bytes.len() { return Err(JsonError { at: p.at, what: "more after the value" }); }
        Ok(v)
    }
    fn write(&self) -> String {
        let mut out = String::new();
        write_json(self, &mut out);
        out
    }
    fn get(&self, name: &str) -> Option<&Json> {
        match self { Json::Object(members) => members.iter().find(|m| m.0 == name).map(|m| &m.1), _ => None }
    }
    fn as_i64(&self) -> Option<i64> { match self { Json::Number(n) => n.parse().ok(), _ => None } }
    fn as_str(&self) -> Option<&str> { match self { Json::Text(t) => Some(t), _ => None } }
    fn as_bool(&self) -> Option<bool> { match self { Json::Bool(b) => Some(*b), _ => None } }
    fn as_array(&self) -> Option<&Vec<Json>> { match self { Json::Array(items) => Some(items), _ => None } }
    fn from_i64(n: i64) -> Json { Json::Number(n.to_string()) }
    fn from_str(text: &str) -> Json { Json::Text(text.to_string()) }
}

struct Parser<'a> { bytes: &'a [u8], at: usize }

impl<'a> Parser<'a> {
    fn fail<T>(&self, what: &'static str) -> Result<T, JsonError> { Err(JsonError { at: self.at, what }) }
    fn peek(&self) -> Option<u8> { self.bytes.get(self.at).copied() }
    fn space(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.peek() { self.at += 1; }
    }
    fn word(&mut self, word: &str, value: Json) -> Result<Json, JsonError> {
        if self.bytes[self.at..].starts_with(word.as_bytes()) { self.at += word.len(); Ok(value) } else { self.fail("not a value") }
    }
    fn value(&mut self) -> Result<Json, JsonError> {
        match self.peek() {
            None => self.fail("a value was expected"),
            Some(b'{') => self.object(),
            Some(b'[') => self.array(),
            Some(b'"') => Ok(Json::Text(self.text()?)),
            Some(b't') => self.word("true", Json::Bool(true)),
            Some(b'f') => self.word("false", Json::Bool(false)),
            Some(b'n') => self.word("null", Json::Null),
            Some(_) => self.number(),
        }
    }
    fn digits(&mut self) -> usize {
        let start = self.at;
        while let Some(b'0'..=b'9') = self.peek() { self.at += 1; }
        self.at - start
    }
    // `-`? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?
    fn number(&mut self) -> Result<Json, JsonError> {
        let start = self.at;
        if self.peek() == Some(b'-') { self.at += 1; }
        let first = self.at;
        let n = self.digits();
        if n == 0 || (self.bytes[first] == b'0' && n > 1) { self.at = start; return self.fail("not a value"); }
        if self.peek() == Some(b'.') {
            self.at += 1;
            if self.digits() == 0 { return self.fail("a digit was expected"); }
        }
        if let Some(b'e' | b'E') = self.peek() {
            self.at += 1;
            if let Some(b'+' | b'-') = self.peek() { self.at += 1; }
            if self.digits() == 0 { return self.fail("a digit was expected"); }
        }
        Ok(Json::Number(String::from_utf8_lossy(&self.bytes[start..self.at]).into_owned()))
    }
    fn hex(&self, i: usize) -> Option<u32> {
        let h = self.bytes.get(i..i + 4)?;
        u32::from_str_radix(std::str::from_utf8(h).ok()?, 16).ok()
    }
    fn text(&mut self) -> Result<String, JsonError> {
        let mut out: Vec<u8> = Vec::new();
        self.at += 1;
        loop {
            let b = match self.peek() { Some(b) => b, None => return self.fail("the string has no end") };
            match b {
                b'"' => { self.at += 1; break; }
                0..=31 => return self.fail("a control character in a string"),
                b'\\' => {
                    let e = match self.bytes.get(self.at + 1) { Some(&e) => e, None => return self.fail("the string has no end") };
                    if e == b'u' {
                        let c = match self.hex(self.at + 2) { Some(c) => c, None => return self.fail("four hex digits were expected") };
                        let mut used = 6;
                        let code = if (0xD800..0xDC00).contains(&c) && self.bytes.get(self.at + 6..self.at + 8) == Some(b"\\u") {
                            match self.hex(self.at + 8) {
                                Some(low) if (0xDC00..0xE000).contains(&low) => { used = 12; 0x10000 + (c - 0xD800) * 1024 + (low - 0xDC00) }
                                _ => 0xFFFD,
                            }
                        } else { c };
                        let ch = char::from_u32(code).unwrap_or('\u{FFFD}');
                        out.extend_from_slice(ch.encode_utf8(&mut [0; 4]).as_bytes());
                        self.at += used;
                    } else {
                        let c = match e {
                            b'"' => b'"', b'\\' => b'\\', b'/' => b'/', b'b' => 8, b'f' => 12,
                            b'n' => b'\n', b'r' => b'\r', b't' => b'\t',
                            _ => return self.fail("not an escape"),
                        };
                        out.push(c);
                        self.at += 2;
                    }
                }
                _ => { out.push(b); self.at += 1; }
            }
        }
        String::from_utf8(out).or_else(|_| self.fail("the string is not UTF-8"))
    }
    fn array(&mut self) -> Result<Json, JsonError> {
        let mut items = Vec::new();
        self.at += 1;
        self.space();
        if self.peek() == Some(b']') { self.at += 1; return Ok(Json::Array(items)); }
        loop {
            items.push(self.value()?);
            self.space();
            match self.peek() {
                Some(b',') => { self.at += 1; self.space(); }
                Some(b']') => { self.at += 1; return Ok(Json::Array(items)); }
                _ => return self.fail("`,` or `]` was expected"),
            }
        }
    }
    fn object(&mut self) -> Result<Json, JsonError> {
        let mut members = Vec::new();
        self.at += 1;
        self.space();
        if self.peek() == Some(b'}') { self.at += 1; return Ok(Json::Object(members)); }
        loop {
            if self.peek() != Some(b'"') { return self.fail("a name was expected"); }
            let name = self.text()?;
            self.space();
            if self.peek() != Some(b':') { return self.fail("`:` was expected"); }
            self.at += 1;
            self.space();
            let v = self.value()?;
            members.push((name, v));
            self.space();
            match self.peek() {
                Some(b',') => { self.at += 1; self.space(); }
                Some(b'}') => { self.at += 1; return Ok(Json::Object(members)); }
                _ => return self.fail("`,` or `}` was expected"),
            }
        }
    }
}

fn write_text(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 32 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_json(value: &Json, out: &mut String) {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Json::Number(n) => out.push_str(n),
        Json::Text(t) => write_text(t, out),
        Json::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 { out.push(','); }
                write_json(item, out);
            }
            out.push(']');
        }
        Json::Object(members) => {
            out.push('{');
            for (i, (name, item)) in members.iter().enumerate() {
                if i > 0 { out.push(','); }
                write_text(name, out);
                out.push(':');
                write_json(item, out);
            }
            out.push('}');
        }
    }
}

fn record(i: i64) -> Json {
    let tags = match i % 3 {
        0 => vec![Json::from_str("admin"), Json::from_str("ops")],
        1 => vec![Json::from_str("dev")],
        _ => vec![],
    };
    let note = if i % 7 == 0 { String::from("said \"hi\"\n\tand left\\") } else { format!("plain note {}", i) };
    let address = Json::Object(vec![
        ("city".to_string(), Json::from_str(if i % 2 == 0 { "Zürich" } else { "Lyon" })),
        ("zip".to_string(), Json::from_str(&(10000 + i * 7 % 90000).to_string())),
    ]);
    Json::Object(vec![
        ("id".to_string(), Json::from_i64(i)),
        ("name".to_string(), Json::Text(format!("user{}", i))),
        ("active".to_string(), Json::Bool(i % 5 != 0)),
        ("score".to_string(), Json::Number(format!("{}.{}", i * 37 % 1000, i % 10))),
        ("manager".to_string(), if i % 11 == 0 { Json::Null } else { Json::from_i64(i / 11) }),
        ("tags".to_string(), Json::Array(tags)),
        ("address".to_string(), address),
        ("note".to_string(), Json::Text(note)),
    ])
}

#[derive(Default)]
struct Summary { ids: i64, active: i64, tags: i64, name_bytes: i64, nulls: i64 }

fn summarise(doc: &Json) -> Summary {
    let mut s = Summary::default();
    for r in doc.as_array().into_iter().flatten() {
        if let Some(v) = r.get("id") { s.ids += v.as_i64().unwrap(); }
        if let Some(v) = r.get("active") { if v.as_bool().unwrap() { s.active += 1; } }
        if let Some(v) = r.get("tags") { s.tags += v.as_array().unwrap().len() as i64; }
        if let Some(v) = r.get("name") { s.name_bytes += v.as_str().unwrap().len() as i64; }
        if let Some(Json::Null) = r.get("manager") { s.nulls += 1; }
    }
    s
}

fn main() {
    let records: Vec<Json> = (0..40000).map(record).collect();
    let text = Json::Array(records).write();
    let mut same = 0;
    for _ in 0..3 {
        match Json::parse(&text) {
            Ok(doc) => {
                let s = summarise(&doc);
                println!("{}", s.ids + s.active + s.tags + s.name_bytes + s.nulls);
                if doc.write() == text { same += 1; }
            }
            Err(e) => println!("{}: {}", e.at, e.what),
        }
    }
    println!("{}", same);
    println!("{}", text.len());
}
