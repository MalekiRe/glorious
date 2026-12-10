// An interpreter for a small arithmetic language: a generated program of
// assignments (`v12 = (v3 + 41) * -v7 % 9;`) is tokenized, parsed by
// recursive descent into trees and evaluated, modulo a prime, with the
// variables in a hash map.
use std::collections::HashMap;

const MODULUS: i64 = 1000003;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 { self.state = (self.state * 1103515245 + 12345) & 2147483647; self.state / 16 }
}

// The program's text.
fn gen_expr(rng: &mut Rng, depth: i64, vars: i64, out: &mut String) {
    let r = rng.next() % 10;
    if depth == 0 || r < 3 {
        if vars > 0 && rng.next() % 2 == 0 {
            out.push('v');
            out.push_str(&(rng.next() % vars).to_string());
        } else {
            out.push_str(&(rng.next() % 1000).to_string());
        }
    } else if r < 4 {
        out.push('-');
        gen_expr(rng, depth - 1, vars, out);
    } else if r < 5 {
        out.push('(');
        gen_expr(rng, depth - 1, vars, out);
        out.push(')');
    } else {
        gen_expr(rng, depth - 1, vars, out);
        let ops = ["+", "-", "*", "/", "%"];
        out.push(' ');
        out.push_str(ops[(rng.next() % 5) as usize]);
        out.push(' ');
        gen_expr(rng, depth - 1, vars, out);
    }
}

fn generate(rng: &mut Rng, statements: i64) -> String {
    let mut out = String::new();
    for k in 0..statements {
        out.push('v');
        out.push_str(&(k % 1000).to_string());
        out.push_str(" = ");
        gen_expr(rng, 6, k.min(1000), &mut out);
        out.push_str(";\n");
    }
    out
}

#[derive(Clone, Copy)]
enum Token<'a> { Num(i64), Name(&'a str), Plus, Minus, Star, Slash, Percent, Open, Close, Assign, Semi }

fn tokenize(text: &str) -> Vec<Token<'_>> {
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i] as char;
        if c == ' ' || c == '\n' {
            i += 1;
        } else if c.is_ascii_digit() {
            let mut n = 0;
            while i < bytes.len() && bytes[i].is_ascii_digit() { n = n * 10 + (bytes[i] - b'0') as i64; i += 1; }
            tokens.push(Token::Num(n));
        } else if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') { i += 1; }
            tokens.push(Token::Name(&text[start..i]));
        } else {
            tokens.push(match c {
                '+' => Token::Plus, '-' => Token::Minus, '*' => Token::Star, '/' => Token::Slash, '%' => Token::Percent,
                '(' => Token::Open, ')' => Token::Close, '=' => Token::Assign, ';' => Token::Semi,
                _ => panic!("a character that means nothing here"),
            });
            i += 1;
        }
    }
    tokens
}

enum Op { Add, Sub, Mul, Div, Rem }
enum Expr<'a> { Num(i64), Var(&'a str), Neg(Box<Expr<'a>>), Binary(Op, Box<Expr<'a>>, Box<Expr<'a>>) }
struct Statement<'a> { name: &'a str, value: Expr<'a> }

struct Parser<'a> { tokens: &'a [Token<'a>], at: usize }

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<Token<'a>> { self.tokens.get(self.at).copied() }
    fn next(&mut self) -> Option<Token<'a>> { let t = self.peek(); self.at += 1; t }

    // statement := name `=` expr `;`
    fn statement(&mut self) -> Statement<'a> {
        let name = match self.next() { Some(Token::Name(n)) => n, _ => panic!("a name was expected") };
        let Some(Token::Assign) = self.next() else { panic!("`=` was expected") };
        let value = self.expr();
        let Some(Token::Semi) = self.next() else { panic!("`;` was expected") };
        Statement { name, value }
    }

    // expr := term ((`+` | `-`) term)*
    fn expr(&mut self) -> Expr<'a> {
        let mut left = self.term();
        loop {
            let op = match self.peek() { Some(Token::Plus) => Op::Add, Some(Token::Minus) => Op::Sub, _ => return left };
            self.at += 1;
            let right = self.term();
            left = Expr::Binary(op, Box::new(left), Box::new(right));
        }
    }

    // term := unary ((`*` | `/` | `%`) unary)*
    fn term(&mut self) -> Expr<'a> {
        let mut left = self.unary();
        loop {
            let op = match self.peek() {
                Some(Token::Star) => Op::Mul, Some(Token::Slash) => Op::Div, Some(Token::Percent) => Op::Rem,
                _ => return left,
            };
            self.at += 1;
            let right = self.unary();
            left = Expr::Binary(op, Box::new(left), Box::new(right));
        }
    }

    // unary := `-` unary | number | name | `(` expr `)`
    fn unary(&mut self) -> Expr<'a> {
        match self.next() {
            Some(Token::Minus) => Expr::Neg(Box::new(self.unary())),
            Some(Token::Num(n)) => Expr::Num(n),
            Some(Token::Name(n)) => Expr::Var(n),
            Some(Token::Open) => {
                let inside = self.expr();
                match self.next() { Some(Token::Close) => inside, _ => panic!("`)` was expected") }
            }
            _ => panic!("a value was expected"),
        }
    }
}

fn eval<'a>(e: &Expr<'a>, env: &HashMap<&'a str, i64>) -> i64 {
    match e {
        Expr::Num(n) => n % MODULUS,
        Expr::Var(name) => env.get(name).copied().unwrap_or(0),
        Expr::Neg(inner) => (MODULUS - eval(inner, env)) % MODULUS,
        Expr::Binary(op, l, r) => {
            let a = eval(l, env);
            let b = eval(r, env);
            match op {
                Op::Add => (a + b) % MODULUS,
                Op::Sub => (a - b + MODULUS) % MODULUS,
                Op::Mul => a * b % MODULUS,
                Op::Div => if b == 0 { 0 } else { a / b },
                Op::Rem => if b == 0 { 0 } else { a % b },
            }
        }
    }
}

fn main() {
    let mut rng = Rng { state: 99 };
    let text = generate(&mut rng, 150000);
    let tokens = tokenize(&text);
    let mut parser = Parser { tokens: &tokens, at: 0 };
    let mut program = Vec::new();
    while parser.at < tokens.len() { program.push(parser.statement()); }

    let mut env: HashMap<&str, i64> = HashMap::new();
    let mut checksum = 0;
    for s in &program {
        let v = eval(&s.value, &env);
        env.insert(s.name, v);
        checksum = (checksum * 31 + v) % MODULUS;
    }
    println!("{}", text.len());
    println!("{}", tokens.len());
    println!("{}", checksum);
}
