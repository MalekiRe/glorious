// A bytecode interpreter: a program in a stack machine's assembly language
// is assembled (labels and calls resolved in two passes) and run. The
// program computes the 30th Fibonacci number by naive recursion, counts the
// primes below two million with a sieve held in an array, multiplies two
// 70×70 matrices, and finds the longest Collatz chain below 30,000.
use std::collections::HashMap;

#[derive(Clone, Copy)]
enum Ins {
    Push(i64),
    Load(usize),
    Store(usize),
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Lt,
    Eq,
    Ne,
    Jmp(usize),
    Jz(usize),
    Jnz(usize),
    Call(usize),
    Ret,
    Pop,
    Dup,
    NewArr,
    AGet,
    ASet,
    Print,
}

struct Func {
    entry: usize,
    params: usize,
    locals: usize,
}

struct Program {
    code: Vec<Ins>,
    funcs: Vec<Func>,
    main: usize,
}

// A jump or call whose target is not known yet: where, what kind, to what.
struct Fixup<'a> {
    at: usize,
    kind: u8,
    target: &'a str,
}

fn number(token: &str) -> i64 {
    token.parse().expect("a number was expected")
}

fn assemble(text: &str) -> Program {
    let mut code = Vec::new();
    let mut funcs: Vec<Func> = Vec::new();
    let mut func_index: HashMap<&str, usize> = HashMap::new();
    let mut labels: HashMap<&str, usize> = HashMap::new();
    let mut jumps: Vec<Fixup> = Vec::new();
    let mut calls: Vec<Fixup> = Vec::new();
    for line in text.lines() {
        let source = match line.find(';') {
            Some(i) => &line[..i],
            None => line,
        };
        let tokens: Vec<&str> = source.split_whitespace().collect();
        let mut t = 0;
        while t < tokens.len() {
            let op = tokens[t];
            t += 1;
            if let Some(label) = op.strip_suffix(':') {
                labels.insert(label, code.len());
                continue;
            }
            match op {
                "func" => {
                    func_index.insert(tokens[t], funcs.len());
                    funcs.push(Func {
                        entry: code.len(),
                        params: number(tokens[t + 1]) as usize,
                        locals: number(tokens[t + 2]) as usize,
                    });
                    t += 3;
                }
                "end" => {
                    // The function's jumps, to its own labels.
                    for f in &jumps {
                        let to = *labels.get(f.target).expect("no such label");
                        code[f.at] = match f.kind {
                            0 => Ins::Jmp(to),
                            1 => Ins::Jz(to),
                            _ => Ins::Jnz(to),
                        };
                    }
                    jumps.clear();
                    labels.clear();
                }
                "jmp" | "jz" | "jnz" => {
                    let kind = match op {
                        "jmp" => 0,
                        "jz" => 1,
                        _ => 2,
                    };
                    jumps.push(Fixup { at: code.len(), kind, target: tokens[t] });
                    code.push(Ins::Jmp(0));
                    t += 1;
                }
                "call" => {
                    calls.push(Fixup { at: code.len(), kind: 3, target: tokens[t] });
                    code.push(Ins::Call(0));
                    t += 1;
                }
                "push" => {
                    code.push(Ins::Push(number(tokens[t])));
                    t += 1;
                }
                "load" => {
                    code.push(Ins::Load(number(tokens[t]) as usize));
                    t += 1;
                }
                "store" => {
                    code.push(Ins::Store(number(tokens[t]) as usize));
                    t += 1;
                }
                _ => code.push(match op {
                    "add" => Ins::Add,
                    "sub" => Ins::Sub,
                    "mul" => Ins::Mul,
                    "div" => Ins::Div,
                    "rem" => Ins::Rem,
                    "lt" => Ins::Lt,
                    "eq" => Ins::Eq,
                    "ne" => Ins::Ne,
                    "ret" => Ins::Ret,
                    "pop" => Ins::Pop,
                    "dup" => Ins::Dup,
                    "newarr" => Ins::NewArr,
                    "aget" => Ins::AGet,
                    "aset" => Ins::ASet,
                    "print" => Ins::Print,
                    _ => panic!("an unknown instruction"),
                }),
            }
        }
    }
    for f in &calls {
        code[f.at] = Ins::Call(*func_index.get(f.target).expect("no such function"));
    }
    let main = *func_index.get("main").expect("no main");
    Program { code, funcs, main }
}

struct Frame {
    back: usize,
    base: usize,
}

struct Machine {
    stack: Vec<i64>,
    locals: Vec<i64>,
    frames: Vec<Frame>,
    heap: Vec<Vec<i64>>,
    out: Vec<i64>,
    steps: i64,
}

impl Machine {
    fn pop(&mut self) -> i64 {
        self.stack.pop().expect("the stack is empty")
    }

    fn run(&mut self, p: &Program) {
        let main = &p.funcs[p.main];
        self.locals.resize(main.locals, 0);
        let mut base = 0;
        let mut pc = main.entry;
        loop {
            let ins = p.code[pc];
            pc += 1;
            self.steps += 1;
            match ins {
                Ins::Push(v) => self.stack.push(v),
                Ins::Load(i) => {
                    let v = self.locals[base + i];
                    self.stack.push(v);
                }
                Ins::Store(i) => {
                    let v = self.pop();
                    self.locals[base + i] = v;
                }
                Ins::Add => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push(a + b);
                }
                Ins::Sub => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push(a - b);
                }
                Ins::Mul => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push(a * b);
                }
                Ins::Div => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push(a / b);
                }
                Ins::Rem => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push(a % b);
                }
                Ins::Lt => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push((a < b) as i64);
                }
                Ins::Eq => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push((a == b) as i64);
                }
                Ins::Ne => {
                    let b = self.pop();
                    let a = self.pop();
                    self.stack.push((a != b) as i64);
                }
                Ins::Jmp(to) => pc = to,
                Ins::Jz(to) => {
                    if self.pop() == 0 {
                        pc = to;
                    }
                }
                Ins::Jnz(to) => {
                    if self.pop() != 0 {
                        pc = to;
                    }
                }
                Ins::Call(f) => {
                    let callee = &p.funcs[f];
                    self.frames.push(Frame { back: pc, base });
                    base = self.locals.len();
                    self.locals.resize(base + callee.locals, 0);
                    for k in (0..callee.params).rev() {
                        let v = self.pop();
                        self.locals[base + k] = v;
                    }
                    pc = callee.entry;
                }
                Ins::Ret => {
                    self.locals.truncate(base);
                    match self.frames.pop() {
                        Some(f) => {
                            pc = f.back;
                            base = f.base;
                        }
                        None => return,
                    }
                }
                Ins::Pop => {
                    self.pop();
                }
                Ins::Dup => {
                    let v = self.pop();
                    self.stack.push(v);
                    self.stack.push(v);
                }
                Ins::NewArr => {
                    let n = self.pop();
                    self.heap.push(vec![0; n as usize]);
                    self.stack.push((self.heap.len() - 1) as i64);
                }
                Ins::AGet => {
                    let i = self.pop();
                    let h = self.pop();
                    let v = self.heap[h as usize][i as usize];
                    self.stack.push(v);
                }
                Ins::ASet => {
                    let v = self.pop();
                    let i = self.pop();
                    let h = self.pop();
                    self.heap[h as usize][i as usize] = v;
                }
                Ins::Print => {
                    let v = self.pop();
                    self.out.push(v);
                }
            }
        }
    }
}

const SOURCE: &str = "\
; Four programs, their results printed.
func main 0 0
    push 30 call fib print
    push 2000000 call sieve print
    push 70 call matmul print
    push 30000 call collatz print
    push 0 ret
end

func fib 1 1          ; n
    load 0 push 2 lt jz big
    load 0 ret
big:
    load 0 push 1 sub call fib
    load 0 push 2 sub call fib
    add ret
end

func sieve 1 5        ; n, marks, i, j, count
    load 0 newarr store 1
    push 2 store 2
outer:
    load 2 load 0 lt jz done
    load 1 load 2 aget jnz next
    load 4 push 1 add store 4
    load 2 load 2 mul store 3
inner:
    load 3 load 0 lt jz next
    load 1 load 3 push 1 aset
    load 3 load 2 add store 3
    jmp inner
next:
    load 2 push 1 add store 2
    jmp outer
done:
    load 4 ret
end

func matmul 1 8       ; n, a, b, i, j, k, sum, total
    load 0 load 0 mul dup newarr store 1 newarr store 2
    push 0 store 3
fill:
    load 3 load 0 load 0 mul lt jz filled
    load 1 load 3 load 3 push 7 rem aset
    load 2 load 3 load 3 push 3 mul push 11 rem aset
    load 3 push 1 add store 3
    jmp fill
filled:
    push 0 store 7
    push 0 store 3
rows:
    load 3 load 0 lt jz rows_done
    push 0 store 4
cols:
    load 4 load 0 lt jz cols_done
    push 0 store 6
    push 0 store 5
dot:
    load 5 load 0 lt jz dot_done
    load 6
    load 1 load 3 load 0 mul load 5 add aget
    load 2 load 5 load 0 mul load 4 add aget
    mul add store 6
    load 5 push 1 add store 5
    jmp dot
dot_done:
    load 7 push 31 mul load 6 add push 1000003 rem store 7
    load 4 push 1 add store 4
    jmp cols
cols_done:
    load 3 push 1 add store 3
    jmp rows
rows_done:
    load 7 ret
end

func collatz 1 6      ; limit, n, x, steps, best, best_n
    push 1 store 1
    push 0 store 4
numbers:
    load 1 load 0 lt jz numbers_done
    load 1 store 2
    push 0 store 3
walk:
    load 2 push 1 ne jz walked
    load 2 push 2 rem jz even
    load 2 push 3 mul push 1 add store 2
    jmp counted
even:
    load 2 push 2 div store 2
counted:
    load 3 push 1 add store 3
    jmp walk
walked:
    load 4 load 3 lt jz not_best
    load 3 store 4 load 1 store 5
not_best:
    load 1 push 1 add store 1
    jmp numbers
numbers_done:
    load 4 push 1000000 mul load 5 add ret
end
";

fn main() {
    let program = assemble(SOURCE);
    println!("{}", program.code.len());
    let mut m = Machine { stack: Vec::new(), locals: Vec::new(), frames: Vec::new(), heap: Vec::new(), out: Vec::new(), steps: 0 };
    m.run(&program);
    for v in &m.out {
        println!("{}", v);
    }
    println!("{}", m.steps);
}
