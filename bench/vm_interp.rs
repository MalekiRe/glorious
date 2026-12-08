// Stack-based bytecode VM interpreter executing a rich instruction set
// (arithmetic, bitwise ops, comparisons, branches, function calls/returns with
// local frames, and heap array allocation/load/store) for ~40M instructions.

#[derive(Clone, Copy)]
enum Op {
    Push(i64),
    #[allow(dead_code)]
    Pop,
    Dup,
    Add,
    Sub,
    Mul,
    #[allow(dead_code)]
    Div,
    Mod,
    BitXor,
    BitAnd,
    Shr,
    Lt,
    #[allow(dead_code)]
    Eq,
    Load(usize),
    Store(usize),
    Jmp(usize),
    Jz(usize),
    Jnz(usize),
    Call(usize, usize, usize),
    Ret,
    Alloc,
    ArrGet,
    ArrSet,
    ArrLen,
    Halt,
}

struct Frame {
    ret_ip: usize,
    prev_fp: usize,
}

fn build_program() -> Vec<Op> {
    let mut code = Vec::new();
    let jmp_main = code.len();
    code.push(Op::Jmp(0));

    // fn mix(x=0, k=1)
    let fn_mix = code.len();
    code.push(Op::Load(0));
    code.push(Op::Push(1664525));
    code.push(Op::Mul);
    code.push(Op::Push(1013904223));
    code.push(Op::Add);
    code.push(Op::Load(1));
    code.push(Op::Push(2654435));
    code.push(Op::Mul);
    code.push(Op::BitXor);
    code.push(Op::Push(2147483647));
    code.push(Op::BitAnd);
    code.push(Op::Ret);

    // fn array_pass(len=0, seed=1) locals: arr=2, i=3, pass=4, acc=5, v=6
    let fn_array_pass = code.len();
    code.push(Op::Load(0));
    code.push(Op::Alloc);
    code.push(Op::Store(2));

    code.push(Op::Push(0));
    code.push(Op::Store(3));
    let fill_loop = code.len();
    code.push(Op::Load(3));
    code.push(Op::Load(0));
    code.push(Op::Lt);
    let fill_exit_jmp = code.len();
    code.push(Op::Jz(0));

    code.push(Op::Load(1));
    code.push(Op::Load(3));
    code.push(Op::Call(fn_mix, 2, 2));
    code.push(Op::Dup);
    code.push(Op::Store(1));
    code.push(Op::Push(10007));
    code.push(Op::Mod);
    code.push(Op::Store(6));
    code.push(Op::Load(2));
    code.push(Op::Load(3));
    code.push(Op::Load(6));
    code.push(Op::ArrSet);

    code.push(Op::Load(3));
    code.push(Op::Push(1));
    code.push(Op::Add);
    code.push(Op::Store(3));
    code.push(Op::Jmp(fill_loop));
    let after_fill = code.len();
    code[fill_exit_jmp] = Op::Jz(after_fill);

    code.push(Op::Push(0));
    code.push(Op::Store(4));
    let pass_loop = code.len();
    code.push(Op::Load(4));
    code.push(Op::Push(3));
    code.push(Op::Lt);
    let pass_exit_jmp = code.len();
    code.push(Op::Jz(0));

    code.push(Op::Push(1));
    code.push(Op::Store(3));
    let inner_loop = code.len();
    code.push(Op::Load(3));
    code.push(Op::Load(0));
    code.push(Op::Push(1));
    code.push(Op::Sub);
    code.push(Op::Lt);
    let inner_exit_jmp = code.len();
    code.push(Op::Jz(0));

    code.push(Op::Load(2));
    code.push(Op::Load(3));
    code.push(Op::Push(1));
    code.push(Op::Sub);
    code.push(Op::ArrGet);

    code.push(Op::Load(2));
    code.push(Op::Load(3));
    code.push(Op::ArrGet);
    code.push(Op::Push(2));
    code.push(Op::Mul);
    code.push(Op::Add);

    code.push(Op::Load(2));
    code.push(Op::Load(3));
    code.push(Op::Push(1));
    code.push(Op::Add);
    code.push(Op::ArrGet);
    code.push(Op::Add);

    code.push(Op::Push(2));
    code.push(Op::Shr);
    code.push(Op::Store(6));

    code.push(Op::Load(6));
    code.push(Op::Push(1));
    code.push(Op::BitAnd);
    let skip_even_jmp = code.len();
    code.push(Op::Jnz(0));

    code.push(Op::Load(6));
    code.push(Op::Load(3));
    code.push(Op::Push(7));
    code.push(Op::Mul);
    code.push(Op::BitXor);
    code.push(Op::Push(65535));
    code.push(Op::BitAnd);
    code.push(Op::Store(6));

    let after_even = code.len();
    code[skip_even_jmp] = Op::Jnz(after_even);

    code.push(Op::Load(2));
    code.push(Op::Load(3));
    code.push(Op::Load(6));
    code.push(Op::ArrSet);

    code.push(Op::Load(3));
    code.push(Op::Push(1));
    code.push(Op::Add);
    code.push(Op::Store(3));
    code.push(Op::Jmp(inner_loop));
    let after_inner = code.len();
    code[inner_exit_jmp] = Op::Jz(after_inner);

    code.push(Op::Load(4));
    code.push(Op::Push(1));
    code.push(Op::Add);
    code.push(Op::Store(4));
    code.push(Op::Jmp(pass_loop));
    let after_pass = code.len();
    code[pass_exit_jmp] = Op::Jz(after_pass);

    code.push(Op::Push(0));
    code.push(Op::Store(5));
    code.push(Op::Push(0));
    code.push(Op::Store(3));
    let sum_loop = code.len();
    code.push(Op::Load(3));
    code.push(Op::Load(2));
    code.push(Op::ArrLen);
    code.push(Op::Lt);
    let sum_exit_jmp = code.len();
    code.push(Op::Jz(0));

    code.push(Op::Load(5));
    code.push(Op::Push(31));
    code.push(Op::Mul);
    code.push(Op::Load(2));
    code.push(Op::Load(3));
    code.push(Op::ArrGet);
    code.push(Op::Add);
    code.push(Op::Push(1073741823));
    code.push(Op::BitAnd);
    code.push(Op::Store(5));

    code.push(Op::Load(3));
    code.push(Op::Push(1));
    code.push(Op::Add);
    code.push(Op::Store(3));
    code.push(Op::Jmp(sum_loop));
    let after_sum = code.len();
    code[sum_exit_jmp] = Op::Jz(after_sum);

    code.push(Op::Load(5));
    code.push(Op::Ret);

    // main
    let main_entry = code.len();
    code[jmp_main] = Op::Jmp(main_entry);

    code.push(Op::Push(0));
    code.push(Op::Store(0));
    code.push(Op::Push(0));
    code.push(Op::Store(1));
    code.push(Op::Push(1234567));
    code.push(Op::Store(2));

    let main_loop = code.len();
    code.push(Op::Load(0));
    code.push(Op::Push(1000));
    code.push(Op::Lt);
    let main_exit_jmp = code.len();
    code.push(Op::Jz(0));

    code.push(Op::Push(192));
    code.push(Op::Load(0));
    code.push(Op::Push(63));
    code.push(Op::BitAnd);
    code.push(Op::Add);
    code.push(Op::Load(2));
    code.push(Op::Call(fn_array_pass, 2, 7));

    code.push(Op::Dup);
    code.push(Op::Load(1));
    code.push(Op::Push(17));
    code.push(Op::Mul);
    code.push(Op::BitXor);
    code.push(Op::Push(1073741823));
    code.push(Op::BitAnd);
    code.push(Op::Store(1));

    code.push(Op::Load(2));
    code.push(Op::Call(fn_mix, 2, 2));
    code.push(Op::Store(2));

    code.push(Op::Load(0));
    code.push(Op::Push(1));
    code.push(Op::Add);
    code.push(Op::Store(0));
    code.push(Op::Jmp(main_loop));

    let main_end = code.len();
    code[main_exit_jmp] = Op::Jz(main_end);
    code.push(Op::Load(1));
    code.push(Op::Halt);
    code
}

fn run_vm(code: &[Op]) -> (i64, i64, usize) {
    let mut stack: Vec<i64> = Vec::with_capacity(256);
    let mut locals: Vec<i64> = vec![0; 64];
    let mut frames: Vec<Frame> = Vec::with_capacity(64);
    let mut heap: Vec<Vec<i64>> = Vec::with_capacity(512);

    let mut ip: usize = 0;
    let mut fp: usize = 0;
    let mut steps: i64 = 0;

    loop {
        steps += 1;
        match code[ip] {
            Op::Push(v) => { stack.push(v); ip += 1; }
            Op::Pop => { stack.pop(); ip += 1; }
            Op::Dup => { let top = stack[stack.len() - 1]; stack.push(top); ip += 1; }
            Op::Add => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(a + b); ip += 1; }
            Op::Sub => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(a - b); ip += 1; }
            Op::Mul => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(a * b); ip += 1; }
            Op::Div => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(if b == 0 { 0 } else { a / b }); ip += 1; }
            Op::Mod => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(if b == 0 { 0 } else { a % b }); ip += 1; }
            Op::BitXor => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(a ^ b); ip += 1; }
            Op::BitAnd => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(a & b); ip += 1; }
            Op::Shr => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(a >> b); ip += 1; }
            Op::Lt => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(if a < b { 1 } else { 0 }); ip += 1; }
            Op::Eq => { let b = stack.pop().unwrap(); let a = stack.pop().unwrap(); stack.push(if a == b { 1 } else { 0 }); ip += 1; }
            Op::Load(slot) => { stack.push(locals[fp + slot]); ip += 1; }
            Op::Store(slot) => { let v = stack.pop().unwrap(); locals[fp + slot] = v; ip += 1; }
            Op::Jmp(target) => { ip = target; }
            Op::Jz(target) => { let v = stack.pop().unwrap(); ip = if v == 0 { target } else { ip + 1 }; }
            Op::Jnz(target) => { let v = stack.pop().unwrap(); ip = if v != 0 { target } else { ip + 1 }; }
            Op::Call(target, n_args, n_locals) => {
                let new_fp = fp + 8;
                if new_fp + n_locals > locals.len() {
                    locals.resize(new_fp + n_locals + 16, 0);
                }
                frames.push(Frame { ret_ip: ip + 1, prev_fp: fp });
                let mut k = n_args;
                while k > 0 {
                    k -= 1;
                    locals[new_fp + k] = stack.pop().unwrap();
                }
                fp = new_fp;
                ip = target;
            }
            Op::Ret => {
                let f = frames.pop().unwrap();
                fp = f.prev_fp;
                ip = f.ret_ip;
            }
            Op::Alloc => {
                let len = stack.pop().unwrap() as usize;
                let id = heap.len();
                heap.push(vec![0; len]);
                stack.push(id as i64);
                ip += 1;
            }
            Op::ArrGet => {
                let idx = stack.pop().unwrap() as usize;
                let id = stack.pop().unwrap() as usize;
                stack.push(heap[id][idx]);
                ip += 1;
            }
            Op::ArrSet => {
                let val = stack.pop().unwrap();
                let idx = stack.pop().unwrap() as usize;
                let id = stack.pop().unwrap() as usize;
                heap[id][idx] = val;
                ip += 1;
            }
            Op::ArrLen => {
                let id = stack.pop().unwrap() as usize;
                stack.push(heap[id].len() as i64);
                ip += 1;
            }
            Op::Halt => break,
        }
    }

    let result = stack.pop().unwrap_or(0);
    (steps, result, heap.len())
}

fn main() {
    let code = build_program();
    let (steps, result, allocs) = run_vm(&code);
    println!("{}", steps);
    println!("{}", allocs);
    println!("{}", result);
}
