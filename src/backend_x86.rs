use crate::elf64::{build_elf64, data_vaddr_for_text};
use crate::mir::*;
use crate::x86_64::{Assembler, Cond, Label, Reg};
use std::collections::HashMap;

const ARG_REGS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9];
const INITIAL_HEAP_BYTES: i64 = 64 * 1024 * 1024; // 64 MiB bump heap

fn align_up_usize(val: usize, align: usize) -> usize {
    (val + align - 1) & !(align - 1)
}

struct RuntimeLabels {
    alloc: Label,
    memcpy: Label,
    write_all: Label,
    print_str: Label,
    print_u64: Label,
    print_i64: Label,
    print_bool: Label,
    vec_new: Label,
    vec_push: Label,
    vec_pop: Label,
    arena_alloc: Label,
    str_new: Label,
    str_from: Label,
    str_push_byte: Label,
    str_push_str: Label,
    str_eq: Label,
    str_to_cstr: Label,
    map_new: Label,
    map_insert: Label,
    map_contains: Label,
    map_get: Label,
    fs_write: Label,
    fs_write_exe: Label,
    fs_read: Label,
    env_args: Label,
}

struct DataLayout {
    rodata: Vec<u8>,
    str_hdr_vaddrs: Vec<u64>,
    nl_vaddr: u64,
    true_hdr_vaddr: u64,
    false_hdr_vaddr: u64,
    io_err_hdr_vaddr: u64,
    g_heap_ptr: u64,
    g_heap_end: u64,
    g_entry_rsp: u64,
    bss_size: usize,
}

impl DataLayout {
    fn build(strings: &[String], data_vaddr: u64) -> Self {
        let mut rodata = Vec::new();
        let mut emit_str_hdr = |s: &[u8]| -> u64 {
            let bytes_off = rodata.len();
            rodata.extend_from_slice(s);
            rodata.push(0); // NUL terminator
            while rodata.len() % 8 != 0 {
                rodata.push(0);
            }
            let hdr_off = rodata.len();
            rodata.extend_from_slice(&(s.len() as u64).to_le_bytes()); // len
            rodata.extend_from_slice(&0u64.to_le_bytes()); // cap = 0 (static)
            rodata.extend_from_slice(&(data_vaddr + bytes_off as u64).to_le_bytes()); // ptr
            data_vaddr + hdr_off as u64
        };

        let mut str_hdr_vaddrs = Vec::with_capacity(strings.len());
        for s in strings {
            str_hdr_vaddrs.push(emit_str_hdr(s.as_bytes()));
        }

        let true_hdr_vaddr = emit_str_hdr(b"true");
        let false_hdr_vaddr = emit_str_hdr(b"false");
        let io_err_hdr_vaddr = emit_str_hdr(b"io error");

        let nl_off = rodata.len();
        rodata.push(b'\n');
        let nl_vaddr = data_vaddr + nl_off as u64;

        while rodata.len() % 8 != 0 {
            rodata.push(0);
        }
        let bss_start = data_vaddr + rodata.len() as u64;
        let g_heap_ptr = bss_start;
        let g_heap_end = bss_start + 8;
        let g_entry_rsp = bss_start + 16;

        Self {
            rodata,
            str_hdr_vaddrs,
            nl_vaddr,
            true_hdr_vaddr,
            false_hdr_vaddr,
            io_err_hdr_vaddr,
            g_heap_ptr,
            g_heap_end,
            g_entry_rsp,
            bss_size: 24,
        }
    }
}

/// Compile a verified `MirProgram` directly into a standalone x86-64 Linux ELF64 executable.
/// Zero external toolchain (`rustc`, `gcc`, `ld`, `libc`) required.
pub fn compile_to_elf64(mir: &MirProgram) -> Vec<u8> {
    // Pass 1: assemble to compute exact `.text` length (usually << 2 MiB)
    let probe_data_vaddr = 0x60_0000u64;
    let probe_text = assemble_program(mir, probe_data_vaddr).0;
    let final_data_vaddr = data_vaddr_for_text(probe_text.len());
    let (text, data) = assemble_program(mir, final_data_vaddr);
    build_elf64(&text, &data.rodata, data.bss_size, 0, final_data_vaddr)
}

fn assemble_program(mir: &MirProgram, data_vaddr: u64) -> (Vec<u8>, DataLayout) {
    let data = DataLayout::build(&mir.strings, data_vaddr);
    let mut a = Assembler::new();

    let rt = RuntimeLabels {
        alloc: a.new_label(),
        memcpy: a.new_label(),
        write_all: a.new_label(),
        print_str: a.new_label(),
        print_u64: a.new_label(),
        print_i64: a.new_label(),
        print_bool: a.new_label(),
        vec_new: a.new_label(),
        vec_push: a.new_label(),
        vec_pop: a.new_label(),
        arena_alloc: a.new_label(),
        str_new: a.new_label(),
        str_from: a.new_label(),
        str_push_byte: a.new_label(),
        str_push_str: a.new_label(),
        str_eq: a.new_label(),
        str_to_cstr: a.new_label(),
        map_new: a.new_label(),
        map_insert: a.new_label(),
        map_contains: a.new_label(),
        map_get: a.new_label(),
        fs_write: a.new_label(),
        fs_write_exe: a.new_label(),
        fs_read: a.new_label(),
        env_args: a.new_label(),
    };

    let mut fn_labels: HashMap<String, Label> = HashMap::new();
    for f in &mir.funcs {
        fn_labels.insert(f.name.clone(), a.new_label());
    }

    // === _start (at offset 0 of .text) ===
    // Save original rsp for env::args()
    a.mov_ri64(Reg::Rax, data.g_entry_rsp as i64);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rsp);

    // Initial mmap(0, 64 MiB, PROT_READ|PROT_WRITE=3, MAP_PRIVATE|MAP_ANONYMOUS=0x22, -1, 0)
    a.mov_ri32(Reg::Rax, 9);
    a.xor_rr(Reg::Rdi, Reg::Rdi);
    a.mov_ri64(Reg::Rsi, INITIAL_HEAP_BYTES);
    a.mov_ri32(Reg::Rdx, 3);
    a.mov_ri32(Reg::R10, 0x22);
    a.mov_ri64(Reg::R8, -1);
    a.xor_rr(Reg::R9, Reg::R9);
    a.syscall();

    // Initialize bump heap pointers
    a.mov_ri64(Reg::Rbx, data.g_heap_ptr as i64);
    a.mov_store_disp(Reg::Rbx, 0, Reg::Rax);
    a.mov_ri64(Reg::R12, INITIAL_HEAP_BYTES);
    a.add_rr(Reg::Rax, Reg::R12);
    a.mov_ri64(Reg::Rbx, data.g_heap_end as i64);
    a.mov_store_disp(Reg::Rbx, 0, Reg::Rax);

    // Align rsp to 16 bytes and call main
    a.and_ri32(Reg::Rsp, -16);
    if let Some(&main_lbl) = fn_labels.get("main") {
        a.call_label(main_lbl);
    }

    // exit_group(0)
    a.mov_ri32(Reg::Rax, 231);
    a.xor_rr(Reg::Rdi, Reg::Rdi);
    a.syscall();

    // === Syscall Runtime Library ===
    emit_runtime(&mut a, &rt, &data);

    // === User Functions ===
    for f in &mir.funcs {
        let lbl = fn_labels[&f.name];
        emit_fn(&mut a, f, lbl, &fn_labels, &rt, &data);
    }

    (a.finish(), data)
}

fn slot_disp(slot: usize) -> i32 {
    -((slot as i32 + 1) * 8)
}

fn emit_fn(
    a: &mut Assembler,
    f: &MirFn,
    fn_lbl: Label,
    fn_labels: &HashMap<String, Label>,
    rt: &RuntimeLabels,
    data: &DataLayout,
) {
    a.bind_label(fn_lbl);
    a.push(Reg::Rbp);
    a.mov_rr(Reg::Rbp, Reg::Rsp);

    let frame_size = align_up_usize(f.num_locals.max(1) * 8, 16) as i32;
    a.sub_ri32(Reg::Rsp, frame_size);

    // Save incoming arguments into their parameter local slots
    for (i, &pslot) in f.params.iter().enumerate() {
        if i < 6 {
            a.mov_store_disp(Reg::Rbp, slot_disp(pslot), ARG_REGS[i]);
        } else {
            let caller_off = 16 + ((i - 6) as i32) * 8;
            a.mov_load_disp(Reg::Rax, Reg::Rbp, caller_off);
            a.mov_store_disp(Reg::Rbp, slot_disp(pslot), Reg::Rax);
        }
    }

    let mut bb_labels: HashMap<usize, Label> = HashMap::new();
    for bb in &f.blocks {
        bb_labels.insert(bb.id, a.new_label());
    }

    for bb in &f.blocks {
        a.bind_label(bb_labels[&bb.id]);
        for inst in &bb.insts {
            emit_inst(a, inst, fn_labels, rt, data);
        }
        match &bb.term {
            MirTerm::Goto(target) => {
                a.jmp(bb_labels[target]);
            }
            MirTerm::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*cond));
                a.test_rr(Reg::Rax, Reg::Rax);
                a.jcc(Cond::Ne, bb_labels[then_bb]);
                a.jmp(bb_labels[else_bb]);
            }
            MirTerm::Return(val_opt) => {
                if let Some(v) = val_opt {
                    a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*v));
                } else {
                    a.xor_rr(Reg::Rax, Reg::Rax);
                }
                a.mov_rr(Reg::Rsp, Reg::Rbp);
                a.pop(Reg::Rbp);
                a.ret();
            }
            MirTerm::Unreachable => {
                // Should never execute; exit(1) defensively
                a.mov_ri32(Reg::Rax, 231);
                a.mov_ri32(Reg::Rdi, 1);
                a.syscall();
            }
        }
    }
}

fn emit_inst(
    a: &mut Assembler,
    inst: &MirInst,
    fn_labels: &HashMap<String, Label>,
    rt: &RuntimeLabels,
    data: &DataLayout,
) {
    match inst {
        MirInst::ConstInt { dst, val } => {
            a.mov_ri64(Reg::Rax, *val);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::ConstStr { dst, str_id } => {
            let addr = data.str_hdr_vaddrs[*str_id] as i64;
            a.mov_ri64(Reg::Rax, addr);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::Copy { dst, src } => {
            if dst != src {
                a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*src));
                a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
            }
        }
        MirInst::Unary { dst, op, src } => {
            a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*src));
            match op {
                MirUnaryOp::Neg => a.neg_r(Reg::Rax),
                MirUnaryOp::Not => {
                    a.xor_ri32(Reg::Rax, 1);
                    a.and_ri32(Reg::Rax, 1);
                }
            }
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::Binary { dst, op, lhs, rhs } => {
            a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*lhs));
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*rhs));
            match op {
                MirBinOp::Add => a.add_rr(Reg::Rax, Reg::Rcx),
                MirBinOp::Sub => a.sub_rr(Reg::Rax, Reg::Rcx),
                MirBinOp::Mul => a.imul_rr(Reg::Rax, Reg::Rcx),
                MirBinOp::SDiv => {
                    a.cqo();
                    a.idiv_r(Reg::Rcx);
                }
                MirBinOp::UDiv => {
                    a.xor_rr(Reg::Rdx, Reg::Rdx);
                    a.div_r(Reg::Rcx);
                }
                MirBinOp::SMod => {
                    a.cqo();
                    a.idiv_r(Reg::Rcx);
                    a.mov_rr(Reg::Rax, Reg::Rdx);
                }
                MirBinOp::UMod => {
                    a.xor_rr(Reg::Rdx, Reg::Rdx);
                    a.div_r(Reg::Rcx);
                    a.mov_rr(Reg::Rax, Reg::Rdx);
                }
                MirBinOp::BitAnd => a.and_rr(Reg::Rax, Reg::Rcx),
                MirBinOp::BitOr => a.or_rr(Reg::Rax, Reg::Rcx),
                MirBinOp::BitXor => a.xor_rr(Reg::Rax, Reg::Rcx),
                MirBinOp::Shl => a.shl_cl(Reg::Rax),
                MirBinOp::UShr => a.shr_cl(Reg::Rax),
                MirBinOp::SShr => a.sar_cl(Reg::Rax),
                MirBinOp::Eq => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::E);
                    a.movzx_rax_al();
                }
                MirBinOp::Ne => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::Ne);
                    a.movzx_rax_al();
                }
                MirBinOp::SLt => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::L);
                    a.movzx_rax_al();
                }
                MirBinOp::SLe => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::Le);
                    a.movzx_rax_al();
                }
                MirBinOp::SGt => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::G);
                    a.movzx_rax_al();
                }
                MirBinOp::SGe => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::Ge);
                    a.movzx_rax_al();
                }
                MirBinOp::ULt => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::B);
                    a.movzx_rax_al();
                }
                MirBinOp::ULe => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::Be);
                    a.movzx_rax_al();
                }
                MirBinOp::UGt => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::A);
                    a.movzx_rax_al();
                }
                MirBinOp::UGe => {
                    a.cmp_rr(Reg::Rax, Reg::Rcx);
                    a.setcc_al(Cond::Ae);
                    a.movzx_rax_al();
                }
                MirBinOp::StrEq => {
                    a.mov_rr(Reg::Rdi, Reg::Rax);
                    a.mov_rr(Reg::Rsi, Reg::Rcx);
                    a.call_label(rt.str_eq);
                }
                MirBinOp::StrNe => {
                    a.mov_rr(Reg::Rdi, Reg::Rax);
                    a.mov_rr(Reg::Rsi, Reg::Rcx);
                    a.call_label(rt.str_eq);
                    a.xor_ri32(Reg::Rax, 1);
                }
            }
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::AllocBuf { dst, bytes } => {
            a.mov_ri64(Reg::Rdi, *bytes as i64);
            a.call_label(rt.alloc);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::Load { dst, ptr, offset } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*ptr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, *offset);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::Store { ptr, offset, val } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*ptr));
            a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*val));
            a.mov_store_disp(Reg::Rcx, *offset, Reg::Rax);
        }
        MirInst::LoadElem { dst, vec_hdr, idx } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*vec_hdr));
            a.mov_load_disp(Reg::Rdx, Reg::Rcx, 16); // data_ptr
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*idx));
            a.mov_load_idx8(Reg::Rax, Reg::Rdx, Reg::Rsi);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StoreElem { vec_hdr, idx, val } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*vec_hdr));
            a.mov_load_disp(Reg::Rdx, Reg::Rcx, 16); // data_ptr
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*idx));
            a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*val));
            a.mov_store_idx8(Reg::Rdx, Reg::Rsi, Reg::Rax);
        }
        MirInst::AddrOfLocal { dst, local } => {
            a.lea_disp(Reg::Rax, Reg::Rbp, slot_disp(*local));
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::LoadIndirect { dst, ptr } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*ptr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, 0);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StoreIndirect { ptr, val } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*ptr));
            a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(*val));
            a.mov_store_disp(Reg::Rcx, 0, Reg::Rax);
        }
        MirInst::VecNew { dst } => {
            a.call_label(rt.vec_new);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::VecLen { dst, vec_hdr } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*vec_hdr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, 0);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::VecPush { vec_hdr, val } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*vec_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*val));
            a.call_label(rt.vec_push);
        }
        MirInst::VecPop { dst, vec_hdr } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*vec_hdr));
            a.call_label(rt.vec_pop);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::ArenaAlloc { dst, vec_hdr, val } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*vec_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*val));
            a.call_label(rt.arena_alloc);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StrNew { dst } => {
            a.call_label(rt.str_new);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StrFrom { dst, src } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*src));
            a.call_label(rt.str_from);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StrLen { dst, str_hdr } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*str_hdr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, 0);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StrByteAt { dst, str_hdr, idx } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*str_hdr));
            a.mov_load_disp(Reg::Rdx, Reg::Rcx, 16); // bytes_ptr
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*idx));
            a.movzx_r64_m8(Reg::Rax, Reg::Rdx, Reg::Rsi);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::StrPushByte { str_hdr, byte } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*str_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*byte));
            a.call_label(rt.str_push_byte);
        }
        MirInst::StrPushStr { str_hdr, other } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*str_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*other));
            a.call_label(rt.str_push_str);
        }
        MirInst::MapNew { dst } => {
            a.call_label(rt.map_new);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::MapLen { dst, map_hdr } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*map_hdr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, 0);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::MapInsert { map_hdr, key, val } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*map_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*key));
            a.mov_load_disp(Reg::Rdx, Reg::Rbp, slot_disp(*val));
            a.call_label(rt.map_insert);
        }
        MirInst::MapContains { dst, map_hdr, key } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*map_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*key));
            a.call_label(rt.map_contains);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::MapGet { dst, map_hdr, key } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*map_hdr));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*key));
            a.call_label(rt.map_get);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::OptSome { dst, val } | MirInst::ResOk { dst, val } => {
            a.mov_ri64(Reg::Rdi, 16);
            a.call_label(rt.alloc);
            a.mov_ri32(Reg::Rcx, 1);
            a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*val));
            a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::OptNone { dst } => {
            a.mov_ri64(Reg::Rdi, 16);
            a.call_label(rt.alloc);
            a.xor_rr(Reg::Rcx, Reg::Rcx);
            a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
            a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::ResErr { dst, val } => {
            a.mov_ri64(Reg::Rdi, 16);
            a.call_label(rt.alloc);
            a.xor_rr(Reg::Rcx, Reg::Rcx);
            a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*val));
            a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::TagOf { dst, ptr } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*ptr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, 0);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::PayloadOf { dst, ptr } => {
            a.mov_load_disp(Reg::Rcx, Reg::Rbp, slot_disp(*ptr));
            a.mov_load_disp(Reg::Rax, Reg::Rcx, 8);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::Call { dst, callee, args } => {
            let extra = args.len().saturating_sub(6);
            let pad = if extra % 2 == 1 { 8 } else { 0 };
            if pad > 0 {
                a.sub_ri32(Reg::Rsp, pad);
            }
            for &arg in args.iter().skip(6).rev() {
                a.mov_load_disp(Reg::Rax, Reg::Rbp, slot_disp(arg));
                a.push(Reg::Rax);
            }
            for (i, &arg) in args.iter().take(6).enumerate() {
                a.mov_load_disp(ARG_REGS[i], Reg::Rbp, slot_disp(arg));
            }
            if let Some(&target) = fn_labels.get(callee) {
                a.call_label(target);
            }
            if extra > 0 || pad > 0 {
                a.add_ri32(Reg::Rsp, (extra * 8) as i32 + pad);
            }
            if let Some(d) = dst {
                a.mov_store_disp(Reg::Rbp, slot_disp(*d), Reg::Rax);
            }
        }
        MirInst::Print { fd, kind, val } => {
            a.mov_ri64(Reg::Rdi, *fd);
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*val));
            match kind {
                PrintKind::Str => a.call_label(rt.print_str),
                PrintKind::U64 => a.call_label(rt.print_u64),
                PrintKind::I64 => a.call_label(rt.print_i64),
                PrintKind::Bool => a.call_label(rt.print_bool),
            }
        }
        MirInst::PrintNewline { fd } => {
            a.mov_ri64(Reg::Rdi, *fd);
            a.mov_ri64(Reg::Rsi, data.nl_vaddr as i64);
            a.mov_ri32(Reg::Rdx, 1);
            a.call_label(rt.write_all);
        }
        MirInst::FsReadToString { dst, path } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*path));
            a.call_label(rt.fs_read);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::FsWrite { dst, path, content } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*path));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*content));
            a.call_label(rt.fs_write);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::FsWriteExe { dst, path, bytes } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*path));
            a.mov_load_disp(Reg::Rsi, Reg::Rbp, slot_disp(*bytes));
            a.call_label(rt.fs_write_exe);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::EnvArgs { dst } => {
            a.call_label(rt.env_args);
            a.mov_store_disp(Reg::Rbp, slot_disp(*dst), Reg::Rax);
        }
        MirInst::Exit { code } => {
            a.mov_load_disp(Reg::Rdi, Reg::Rbp, slot_disp(*code));
            a.mov_ri32(Reg::Rax, 231);
            a.syscall();
        }
    }
}

fn emit_runtime(a: &mut Assembler, rt: &RuntimeLabels, data: &DataLayout) {
    // === __rt_alloc(rdi = size) -> rax ===
    // 8-byte aligned bump allocator with automatic mmap refill.
    a.bind_label(rt.alloc);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.add_ri32(Reg::Rdi, 7);
    a.and_ri32(Reg::Rdi, -8);
    a.mov_ri64(Reg::Rbx, data.g_heap_ptr as i64);
    a.mov_load_disp(Reg::Rax, Reg::Rbx, 0);
    a.mov_rr(Reg::R12, Reg::Rax);
    a.add_rr(Reg::R12, Reg::Rdi);
    a.mov_ri64(Reg::Rsi, data.g_heap_end as i64);
    a.mov_load_disp(Reg::Rdx, Reg::Rsi, 0);
    a.cmp_rr(Reg::R12, Reg::Rdx);
    let ok = a.new_label();
    a.jcc(Cond::Be, ok);
    // Refill via mmap
    a.push(Reg::Rdi);
    a.mov_ri64(Reg::Rsi, INITIAL_HEAP_BYTES);
    a.cmp_rr(Reg::Rdi, Reg::Rsi);
    let big_enough = a.new_label();
    a.jcc(Cond::A, big_enough);
    a.mov_rr(Reg::Rdi, Reg::Rsi);
    a.bind_label(big_enough);
    a.mov_rr(Reg::Rsi, Reg::Rdi);
    a.push(Reg::Rsi);
    a.mov_ri32(Reg::Rax, 9);
    a.xor_rr(Reg::Rdi, Reg::Rdi);
    a.mov_ri32(Reg::Rdx, 3);
    a.mov_ri32(Reg::R10, 0x22);
    a.mov_ri64(Reg::R8, -1);
    a.xor_rr(Reg::R9, Reg::R9);
    a.syscall();
    a.pop(Reg::Rsi);
    a.pop(Reg::Rdi);
    a.add_rr(Reg::Rsi, Reg::Rax);
    a.mov_ri64(Reg::Rdx, data.g_heap_end as i64);
    a.mov_store_disp(Reg::Rdx, 0, Reg::Rsi);
    a.mov_rr(Reg::R12, Reg::Rax);
    a.add_rr(Reg::R12, Reg::Rdi);
    a.bind_label(ok);
    a.mov_store_disp(Reg::Rbx, 0, Reg::R12);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_memcpy(rdi = dst, rsi = src, rdx = len) ===
    a.bind_label(rt.memcpy);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    let mc_loop = a.new_label();
    let mc_done = a.new_label();
    a.bind_label(mc_loop);
    a.cmp_rr(Reg::Rcx, Reg::Rdx);
    a.jcc(Cond::Ae, mc_done);
    a.movzx_r64_m8(Reg::Rax, Reg::Rsi, Reg::Rcx);
    a.mov_store_m8(Reg::Rdi, Reg::Rcx, Reg::Rax);
    a.add_ri32(Reg::Rcx, 1);
    a.jmp(mc_loop);
    a.bind_label(mc_done);
    a.ret();

    // === __rt_write_all(rdi = fd, rsi = buf, rdx = len) ===
    a.bind_label(rt.write_all);
    a.mov_ri32(Reg::Rax, 1); // SYS_write
    a.syscall();
    a.ret();

    // === __rt_print_str(rdi = fd, rsi = str_hdr) ===
    a.bind_label(rt.print_str);
    a.mov_load_disp(Reg::Rdx, Reg::Rsi, 0);
    a.mov_load_disp(Reg::Rsi, Reg::Rsi, 16);
    a.call_label(rt.write_all);
    a.ret();

    // === __rt_print_u64(rdi = fd, rsi = val) ===
    a.bind_label(rt.print_u64);
    a.push(Reg::Rbp);
    a.mov_rr(Reg::Rbp, Reg::Rsp);
    a.sub_ri32(Reg::Rsp, 32);
    a.mov_rr(Reg::R8, Reg::Rdi); // save fd
    a.mov_rr(Reg::Rax, Reg::Rsi); // val
    a.lea_disp(Reg::Rsi, Reg::Rbp, -1);
    a.xor_rr(Reg::R9, Reg::R9); // len
    a.mov_ri32(Reg::Rcx, 10);
    a.test_rr(Reg::Rax, Reg::Rax);
    let pu_nonzero = a.new_label();
    a.jcc(Cond::Ne, pu_nonzero);
    // val == 0
    a.mov_ri32(Reg::Rdx, b'0' as i32);
    a.xor_rr(Reg::R10, Reg::R10);
    a.mov_store_m8(Reg::Rsi, Reg::R10, Reg::Rdx);
    a.mov_ri32(Reg::R9, 1);
    let pu_write = a.new_label();
    a.jmp(pu_write);
    a.bind_label(pu_nonzero);
    let pu_loop = a.new_label();
    a.bind_label(pu_loop);
    a.test_rr(Reg::Rax, Reg::Rax);
    let pu_done = a.new_label();
    a.jcc(Cond::E, pu_done);
    a.xor_rr(Reg::Rdx, Reg::Rdx);
    a.div_r(Reg::Rcx); // rax = q, rdx = rem
    a.add_ri32(Reg::Rdx, b'0' as i32);
    a.xor_rr(Reg::R10, Reg::R10);
    a.mov_store_m8(Reg::Rsi, Reg::R10, Reg::Rdx);
    a.sub_ri32(Reg::Rsi, 1);
    a.add_ri32(Reg::R9, 1);
    a.jmp(pu_loop);
    a.bind_label(pu_done);
    a.add_ri32(Reg::Rsi, 1);
    a.bind_label(pu_write);
    a.mov_rr(Reg::Rdi, Reg::R8);
    a.mov_rr(Reg::Rdx, Reg::R9);
    a.call_label(rt.write_all);
    a.mov_rr(Reg::Rsp, Reg::Rbp);
    a.pop(Reg::Rbp);
    a.ret();

    // === __rt_print_i64(rdi = fd, rsi = val) ===
    a.bind_label(rt.print_i64);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.mov_rr(Reg::R12, Reg::Rsi);
    a.cmp_ri32(Reg::R12, 0);
    let pi_pos = a.new_label();
    a.jcc(Cond::Ge, pi_pos);
    // Print '-'
    a.push(Reg::Rbx);
    a.sub_ri32(Reg::Rsp, 8);
    a.mov_ri32(Reg::Rax, b'-' as i32);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_m8(Reg::Rsp, Reg::Rcx, Reg::Rax);
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_rr(Reg::Rsi, Reg::Rsp);
    a.mov_ri32(Reg::Rdx, 1);
    a.call_label(rt.write_all);
    a.add_ri32(Reg::Rsp, 8);
    a.pop(Reg::Rbx);
    a.neg_r(Reg::R12);
    a.bind_label(pi_pos);
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_rr(Reg::Rsi, Reg::R12);
    a.call_label(rt.print_u64);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_print_bool(rdi = fd, rsi = val) ===
    a.bind_label(rt.print_bool);
    a.test_rr(Reg::Rsi, Reg::Rsi);
    let pb_false = a.new_label();
    let pb_do = a.new_label();
    a.jcc(Cond::E, pb_false);
    a.mov_ri64(Reg::Rsi, data.true_hdr_vaddr as i64);
    a.jmp(pb_do);
    a.bind_label(pb_false);
    a.mov_ri64(Reg::Rsi, data.false_hdr_vaddr as i64);
    a.bind_label(pb_do);
    a.call_label(rt.print_str);
    a.ret();

    // === __rt_vec_new() -> rax ===
    a.bind_label(rt.vec_new);
    a.mov_ri64(Reg::Rdi, 24);
    a.call_label(rt.alloc);
    a.push(Reg::Rax);
    a.mov_ri64(Reg::Rdi, 64); // initial cap = 8 elems * 8 bytes
    a.call_label(rt.alloc);
    a.mov_rr(Reg::Rcx, Reg::Rax);
    a.pop(Reg::Rax);
    a.xor_rr(Reg::Rdx, Reg::Rdx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rdx); // len = 0
    a.mov_ri32(Reg::Rdx, 8);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rdx); // cap = 8
    a.mov_store_disp(Reg::Rax, 16, Reg::Rcx); // ptr
    a.ret();

    // === __rt_vec_push(rdi = hdr, rsi = val) ===
    a.bind_label(rt.vec_push);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.mov_rr(Reg::Rbx, Reg::Rdi); // hdr
    a.mov_rr(Reg::R12, Reg::Rsi); // val
    a.mov_load_disp(Reg::R13, Reg::Rbx, 0); // len
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 8); // cap
    a.cmp_rr(Reg::R13, Reg::Rcx);
    let vp_has_room = a.new_label();
    a.jcc(Cond::B, vp_has_room);
    // Grow: new_cap = cap * 2
    a.add_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rbx, 8, Reg::Rcx);
    a.mov_rr(Reg::Rdi, Reg::Rcx);
    a.mov_ri32(Reg::Rax, 8);
    a.imul_rr(Reg::Rdi, Reg::Rax);
    a.call_label(rt.alloc);
    a.push(Reg::Rax); // new_ptr
    a.mov_rr(Reg::Rdi, Reg::Rax);
    a.mov_load_disp(Reg::Rsi, Reg::Rbx, 16); // old_ptr
    a.mov_rr(Reg::Rdx, Reg::R13);
    a.mov_ri32(Reg::Rax, 8);
    a.imul_rr(Reg::Rdx, Reg::Rax);
    a.call_label(rt.memcpy);
    a.pop(Reg::Rax);
    a.mov_store_disp(Reg::Rbx, 16, Reg::Rax);
    a.bind_label(vp_has_room);
    a.mov_load_disp(Reg::Rdx, Reg::Rbx, 16);
    a.mov_store_idx8(Reg::Rdx, Reg::R13, Reg::R12);
    a.add_ri32(Reg::R13, 1);
    a.mov_store_disp(Reg::Rbx, 0, Reg::R13);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_vec_pop(rdi = hdr) -> rax ===
    a.bind_label(rt.vec_pop);
    a.mov_load_disp(Reg::Rcx, Reg::Rdi, 0);
    a.sub_ri32(Reg::Rcx, 1);
    a.mov_store_disp(Reg::Rdi, 0, Reg::Rcx);
    a.mov_load_disp(Reg::Rdx, Reg::Rdi, 16);
    a.mov_load_idx8(Reg::Rax, Reg::Rdx, Reg::Rcx);
    a.ret();

    // === __rt_arena_alloc(rdi = hdr, rsi = val) -> rax (old_len) ===
    a.bind_label(rt.arena_alloc);
    a.push(Reg::Rbx);
    a.mov_load_disp(Reg::Rbx, Reg::Rdi, 0);
    a.call_label(rt.vec_push);
    a.mov_rr(Reg::Rax, Reg::Rbx);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_str_new() -> rax ===
    a.bind_label(rt.str_new);
    a.mov_ri64(Reg::Rdi, 24);
    a.call_label(rt.alloc);
    a.push(Reg::Rax);
    a.mov_ri64(Reg::Rdi, 32);
    a.call_label(rt.alloc);
    a.mov_rr(Reg::Rcx, Reg::Rax);
    a.pop(Reg::Rax);
    a.xor_rr(Reg::Rdx, Reg::Rdx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rdx);
    a.mov_ri32(Reg::Rdx, 32);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rdx);
    a.mov_store_disp(Reg::Rax, 16, Reg::Rcx);
    a.ret();

    // === __rt_str_from(rdi = src_hdr) -> rax ===
    a.bind_label(rt.str_from);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.call_label(rt.str_new);
    a.mov_rr(Reg::R12, Reg::Rax);
    a.mov_rr(Reg::Rdi, Reg::R12);
    a.mov_rr(Reg::Rsi, Reg::Rbx);
    a.call_label(rt.str_push_str);
    a.mov_rr(Reg::Rax, Reg::R12);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_str_push_byte(rdi = hdr, rsi = byte) ===
    a.bind_label(rt.str_push_byte);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.mov_rr(Reg::R12, Reg::Rsi);
    a.mov_load_disp(Reg::R13, Reg::Rbx, 0); // len
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 8); // cap
    a.cmp_rr(Reg::R13, Reg::Rcx);
    let spb_ok = a.new_label();
    a.jcc(Cond::B, spb_ok);
    a.add_rr(Reg::Rcx, Reg::Rcx);
    a.cmp_ri32(Reg::Rcx, 32);
    let spb_cap = a.new_label();
    a.jcc(Cond::Ae, spb_cap);
    a.mov_ri32(Reg::Rcx, 32);
    a.bind_label(spb_cap);
    a.mov_store_disp(Reg::Rbx, 8, Reg::Rcx);
    a.mov_rr(Reg::Rdi, Reg::Rcx);
    a.call_label(rt.alloc);
    a.push(Reg::Rax);
    a.mov_rr(Reg::Rdi, Reg::Rax);
    a.mov_load_disp(Reg::Rsi, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R13);
    a.call_label(rt.memcpy);
    a.pop(Reg::Rax);
    a.mov_store_disp(Reg::Rbx, 16, Reg::Rax);
    a.bind_label(spb_ok);
    a.mov_load_disp(Reg::Rdx, Reg::Rbx, 16);
    a.mov_store_m8(Reg::Rdx, Reg::R13, Reg::R12);
    a.add_ri32(Reg::R13, 1);
    a.mov_store_disp(Reg::Rbx, 0, Reg::R13);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_str_push_str(rdi = dst_hdr, rsi = src_hdr) ===
    a.bind_label(rt.str_push_str);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.mov_rr(Reg::R12, Reg::Rsi);
    a.mov_load_disp(Reg::R13, Reg::R12, 0); // src_len
    a.xor_rr(Reg::R14, Reg::R14);
    let sps_loop = a.new_label();
    let sps_done = a.new_label();
    a.bind_label(sps_loop);
    a.cmp_rr(Reg::R14, Reg::R13);
    a.jcc(Cond::Ae, sps_done);
    a.mov_load_disp(Reg::Rdx, Reg::R12, 16);
    a.movzx_r64_m8(Reg::Rsi, Reg::Rdx, Reg::R14);
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.call_label(rt.str_push_byte);
    a.add_ri32(Reg::R14, 1);
    a.jmp(sps_loop);
    a.bind_label(sps_done);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_str_eq(rdi = a_hdr, rsi = b_hdr) -> rax (0/1) ===
    a.bind_label(rt.str_eq);
    a.mov_load_disp(Reg::Rdx, Reg::Rdi, 0);
    a.mov_load_disp(Reg::Rcx, Reg::Rsi, 0);
    a.cmp_rr(Reg::Rdx, Reg::Rcx);
    let se_false = a.new_label();
    a.jcc(Cond::Ne, se_false);
    a.mov_load_disp(Reg::Rdi, Reg::Rdi, 16);
    a.mov_load_disp(Reg::Rsi, Reg::Rsi, 16);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    let se_loop = a.new_label();
    let se_true = a.new_label();
    a.bind_label(se_loop);
    a.cmp_rr(Reg::Rcx, Reg::Rdx);
    a.jcc(Cond::Ae, se_true);
    a.movzx_r64_m8(Reg::Rax, Reg::Rdi, Reg::Rcx);
    a.movzx_r64_m8(Reg::R8, Reg::Rsi, Reg::Rcx);
    a.cmp_rr(Reg::Rax, Reg::R8);
    a.jcc(Cond::Ne, se_false);
    a.add_ri32(Reg::Rcx, 1);
    a.jmp(se_loop);
    a.bind_label(se_true);
    a.mov_ri32(Reg::Rax, 1);
    a.ret();
    a.bind_label(se_false);
    a.xor_rr(Reg::Rax, Reg::Rax);
    a.ret();

    // === __rt_str_to_cstr(rdi = str_hdr) -> rax ===
    a.bind_label(rt.str_to_cstr);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.mov_load_disp(Reg::R12, Reg::Rbx, 0);
    a.mov_rr(Reg::Rdi, Reg::R12);
    a.add_ri32(Reg::Rdi, 1);
    a.call_label(rt.alloc);
    a.push(Reg::Rax);
    a.mov_rr(Reg::Rdi, Reg::Rax);
    a.mov_load_disp(Reg::Rsi, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R12);
    a.call_label(rt.memcpy);
    a.pop(Reg::Rax);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_m8(Reg::Rax, Reg::R12, Reg::Rcx); // trailing NUL
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_map_new() -> rax ===
    a.bind_label(rt.map_new);
    a.mov_ri64(Reg::Rdi, 24);
    a.call_label(rt.alloc);
    a.push(Reg::Rax);
    a.mov_ri64(Reg::Rdi, 256); // 16 entries * 16 bytes
    a.call_label(rt.alloc);
    a.mov_rr(Reg::Rcx, Reg::Rax);
    a.pop(Reg::Rax);
    a.xor_rr(Reg::Rdx, Reg::Rdx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rdx);
    a.mov_ri32(Reg::Rdx, 16);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rdx);
    a.mov_store_disp(Reg::Rax, 16, Reg::Rcx);
    a.ret();

    // === __rt_map_insert(rdi = map_hdr, rsi = key_hdr, rdx = val) ===
    a.bind_label(rt.map_insert);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.push(Reg::R15);
    a.mov_rr(Reg::Rbx, Reg::Rdi); // map_hdr
    a.mov_rr(Reg::R12, Reg::Rsi); // key_hdr
    a.mov_rr(Reg::R13, Reg::Rdx); // val
    a.mov_load_disp(Reg::R14, Reg::Rbx, 0); // len
    a.xor_rr(Reg::R15, Reg::R15); // i
    let mi_search = a.new_label();
    let mi_append = a.new_label();
    let mi_done = a.new_label();
    a.bind_label(mi_search);
    a.cmp_rr(Reg::R15, Reg::R14);
    a.jcc(Cond::Ae, mi_append);
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 16); // entries_ptr
    a.mov_rr(Reg::Rdx, Reg::R15);
    a.add_rr(Reg::Rdx, Reg::Rdx); // i * 2 (each entry is 16 bytes = 2 qwords)
    a.mov_load_idx8(Reg::Rdi, Reg::Rcx, Reg::Rdx); // entry.key
    a.mov_rr(Reg::Rsi, Reg::R12);
    a.call_label(rt.str_eq);
    a.test_rr(Reg::Rax, Reg::Rax);
    let mi_next = a.new_label();
    a.jcc(Cond::E, mi_next);
    // Found: overwrite val
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R15);
    a.add_rr(Reg::Rdx, Reg::Rdx);
    a.add_ri32(Reg::Rdx, 1);
    a.mov_store_idx8(Reg::Rcx, Reg::Rdx, Reg::R13);
    a.jmp(mi_done);
    a.bind_label(mi_next);
    a.add_ri32(Reg::R15, 1);
    a.jmp(mi_search);
    a.bind_label(mi_append);
    // Grow if len == cap
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 8);
    a.cmp_rr(Reg::R14, Reg::Rcx);
    let mi_room = a.new_label();
    a.jcc(Cond::B, mi_room);
    a.add_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rbx, 8, Reg::Rcx);
    a.mov_rr(Reg::Rdi, Reg::Rcx);
    a.mov_ri32(Reg::Rax, 16);
    a.imul_rr(Reg::Rdi, Reg::Rax);
    a.call_label(rt.alloc);
    a.push(Reg::Rax);
    a.mov_rr(Reg::Rdi, Reg::Rax);
    a.mov_load_disp(Reg::Rsi, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R14);
    a.mov_ri32(Reg::Rax, 16);
    a.imul_rr(Reg::Rdx, Reg::Rax);
    a.call_label(rt.memcpy);
    a.pop(Reg::Rax);
    a.mov_store_disp(Reg::Rbx, 16, Reg::Rax);
    a.bind_label(mi_room);
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R14);
    a.add_rr(Reg::Rdx, Reg::Rdx);
    a.mov_store_idx8(Reg::Rcx, Reg::Rdx, Reg::R12);
    a.add_ri32(Reg::Rdx, 1);
    a.mov_store_idx8(Reg::Rcx, Reg::Rdx, Reg::R13);
    a.add_ri32(Reg::R14, 1);
    a.mov_store_disp(Reg::Rbx, 0, Reg::R14);
    a.bind_label(mi_done);
    a.pop(Reg::R15);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_map_contains(rdi = map_hdr, rsi = key_hdr) -> rax (0/1) ===
    a.bind_label(rt.map_contains);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.mov_rr(Reg::R12, Reg::Rsi);
    a.mov_load_disp(Reg::R13, Reg::Rbx, 0);
    a.xor_rr(Reg::R14, Reg::R14);
    let mc_s = a.new_label();
    let mc_no = a.new_label();
    let mc_yes = a.new_label();
    a.bind_label(mc_s);
    a.cmp_rr(Reg::R14, Reg::R13);
    a.jcc(Cond::Ae, mc_no);
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R14);
    a.add_rr(Reg::Rdx, Reg::Rdx);
    a.mov_load_idx8(Reg::Rdi, Reg::Rcx, Reg::Rdx);
    a.mov_rr(Reg::Rsi, Reg::R12);
    a.call_label(rt.str_eq);
    a.test_rr(Reg::Rax, Reg::Rax);
    a.jcc(Cond::Ne, mc_yes);
    a.add_ri32(Reg::R14, 1);
    a.jmp(mc_s);
    a.bind_label(mc_yes);
    a.mov_ri32(Reg::Rax, 1);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();
    a.bind_label(mc_no);
    a.xor_rr(Reg::Rax, Reg::Rax);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_map_get(rdi = map_hdr, rsi = key_hdr) -> rax (Option<V> ptr) ===
    a.bind_label(rt.map_get);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.mov_rr(Reg::Rbx, Reg::Rdi);
    a.mov_rr(Reg::R12, Reg::Rsi);
    a.mov_load_disp(Reg::R13, Reg::Rbx, 0);
    a.xor_rr(Reg::R14, Reg::R14);
    let mg_s = a.new_label();
    let mg_none = a.new_label();
    let mg_found = a.new_label();
    a.bind_label(mg_s);
    a.cmp_rr(Reg::R14, Reg::R13);
    a.jcc(Cond::Ae, mg_none);
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R14);
    a.add_rr(Reg::Rdx, Reg::Rdx);
    a.mov_load_idx8(Reg::Rdi, Reg::Rcx, Reg::Rdx);
    a.mov_rr(Reg::Rsi, Reg::R12);
    a.call_label(rt.str_eq);
    a.test_rr(Reg::Rax, Reg::Rax);
    a.jcc(Cond::Ne, mg_found);
    a.add_ri32(Reg::R14, 1);
    a.jmp(mg_s);
    a.bind_label(mg_found);
    a.mov_load_disp(Reg::Rcx, Reg::Rbx, 16);
    a.mov_rr(Reg::Rdx, Reg::R14);
    a.add_rr(Reg::Rdx, Reg::Rdx);
    a.add_ri32(Reg::Rdx, 1);
    a.mov_load_idx8(Reg::R12, Reg::Rcx, Reg::Rdx);
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.mov_ri32(Reg::Rcx, 1);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 8, Reg::R12);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();
    a.bind_label(mg_none);
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_fs_write(rdi = path_hdr, rsi = content_hdr) -> rax (Result<(), String>) ===
    a.bind_label(rt.fs_write);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.mov_rr(Reg::R12, Reg::Rsi); // save content_hdr
    a.call_label(rt.str_to_cstr);
    // openat(AT_FDCWD=-100, cstr, O_WRONLY|O_CREAT|O_TRUNC=577, 0o644=420)
    a.mov_rr(Reg::Rsi, Reg::Rax);
    a.mov_ri64(Reg::Rdi, -100);
    a.mov_ri32(Reg::Rdx, 577);
    a.mov_ri32(Reg::R10, 420);
    a.mov_ri32(Reg::Rax, 257);
    a.syscall();
    a.cmp_ri32(Reg::Rax, 0);
    let fw_err = a.new_label();
    a.jcc(Cond::L, fw_err);
    a.mov_rr(Reg::Rbx, Reg::Rax); // fd
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_load_disp(Reg::Rdx, Reg::R12, 0); // len
    a.mov_load_disp(Reg::Rsi, Reg::R12, 16); // bytes_ptr
    a.call_label(rt.write_all);
    // close(fd)
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_ri32(Reg::Rax, 3);
    a.syscall();
    // Return Ok(()) -> [tag=1, payload=0]
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.mov_ri32(Reg::Rcx, 1);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();
    a.bind_label(fw_err);
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.mov_ri64(Reg::Rcx, data.io_err_hdr_vaddr as i64);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_fs_write_exe(rdi = path_hdr, rsi = vec_u8_hdr) -> rax (Result<(), String>) ===
    a.bind_label(rt.fs_write_exe);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.push(Reg::R15);
    a.mov_rr(Reg::R12, Reg::Rsi); // vec_hdr
    a.call_label(rt.str_to_cstr);
    a.mov_rr(Reg::R15, Reg::Rax); // cstr path
    a.mov_load_disp(Reg::R13, Reg::R12, 0); // len
    a.mov_load_disp(Reg::R14, Reg::R12, 16); // qword data_ptr
    // openat(AT_FDCWD=-100, cstr, O_WRONLY|O_CREAT|O_TRUNC=577, 0o755=493)
    a.mov_ri64(Reg::Rdi, -100);
    a.mov_rr(Reg::Rsi, Reg::R15);
    a.mov_ri32(Reg::Rdx, 577);
    a.mov_ri32(Reg::R10, 493);
    a.mov_ri32(Reg::Rax, 257);
    a.syscall();
    a.cmp_ri32(Reg::Rax, 0);
    let fwe_err = a.new_label();
    a.jcc(Cond::L, fwe_err);
    a.mov_rr(Reg::Rbx, Reg::Rax); // fd
    // Allocate packed byte buffer of size max(len, 8)
    a.mov_rr(Reg::Rdi, Reg::R13);
    a.add_ri32(Reg::Rdi, 8);
    a.call_label(rt.alloc);
    a.mov_rr(Reg::R15, Reg::Rax); // packed buf
    a.xor_rr(Reg::Rcx, Reg::Rcx); // i
    let fwe_pack = a.new_label();
    let fwe_pack_done = a.new_label();
    a.bind_label(fwe_pack);
    a.cmp_rr(Reg::Rcx, Reg::R13);
    a.jcc(Cond::Ae, fwe_pack_done);
    a.mov_load_idx8(Reg::Rdx, Reg::R14, Reg::Rcx);
    a.mov_store_m8(Reg::R15, Reg::Rcx, Reg::Rdx);
    a.add_ri32(Reg::Rcx, 1);
    a.jmp(fwe_pack);
    a.bind_label(fwe_pack_done);
    // write_all(fd, packed_buf, len)
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_rr(Reg::Rsi, Reg::R15);
    a.mov_rr(Reg::Rdx, Reg::R13);
    a.call_label(rt.write_all);
    // close(fd)
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_ri32(Reg::Rax, 3);
    a.syscall();
    // Return Ok(()) -> [tag=1, payload=0]
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.mov_ri32(Reg::Rcx, 1);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
    a.pop(Reg::R15);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();
    a.bind_label(fwe_err);
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.mov_ri64(Reg::Rcx, data.io_err_hdr_vaddr as i64);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
    a.pop(Reg::R15);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_fs_read(rdi = path_hdr) -> rax (Result<String, String>) ===
    a.bind_label(rt.fs_read);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.push(Reg::Rbp);
    a.mov_rr(Reg::Rbp, Reg::Rsp);
    a.sub_ri32(Reg::Rsp, 4096); // stack read buffer
    a.call_label(rt.str_to_cstr);
    // openat(AT_FDCWD=-100, cstr, O_RDONLY=0, 0)
    a.mov_rr(Reg::Rsi, Reg::Rax);
    a.mov_ri64(Reg::Rdi, -100);
    a.xor_rr(Reg::Rdx, Reg::Rdx);
    a.xor_rr(Reg::R10, Reg::R10);
    a.mov_ri32(Reg::Rax, 257);
    a.syscall();
    a.cmp_ri32(Reg::Rax, 0);
    let fr_err = a.new_label();
    a.jcc(Cond::L, fr_err);
    a.mov_rr(Reg::Rbx, Reg::Rax); // fd
    a.call_label(rt.str_new);
    a.mov_rr(Reg::R12, Reg::Rax); // out_str
    let fr_loop = a.new_label();
    let fr_done = a.new_label();
    a.bind_label(fr_loop);
    // read(fd, rsp, 4096)
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_rr(Reg::Rsi, Reg::Rsp);
    a.mov_ri32(Reg::Rdx, 4096);
    a.xor_rr(Reg::Rax, Reg::Rax);
    a.syscall();
    a.cmp_ri32(Reg::Rax, 0);
    a.jcc(Cond::Le, fr_done);
    a.mov_rr(Reg::R13, Reg::Rax); // nread
    a.xor_rr(Reg::R14, Reg::R14); // i
    let fr_copy = a.new_label();
    a.bind_label(fr_copy);
    a.cmp_rr(Reg::R14, Reg::R13);
    a.jcc(Cond::Ae, fr_loop);
    a.movzx_r64_m8(Reg::Rsi, Reg::Rsp, Reg::R14);
    a.mov_rr(Reg::Rdi, Reg::R12);
    a.call_label(rt.str_push_byte);
    a.add_ri32(Reg::R14, 1);
    a.jmp(fr_copy);
    a.bind_label(fr_done);
    // close(fd)
    a.mov_rr(Reg::Rdi, Reg::Rbx);
    a.mov_ri32(Reg::Rax, 3);
    a.syscall();
    // Return Ok(out_str)
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.mov_ri32(Reg::Rcx, 1);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 8, Reg::R12);
    a.mov_rr(Reg::Rsp, Reg::Rbp);
    a.pop(Reg::Rbp);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();
    a.bind_label(fr_err);
    a.mov_ri64(Reg::Rdi, 16);
    a.call_label(rt.alloc);
    a.xor_rr(Reg::Rcx, Reg::Rcx);
    a.mov_store_disp(Reg::Rax, 0, Reg::Rcx);
    a.mov_ri64(Reg::Rcx, data.io_err_hdr_vaddr as i64);
    a.mov_store_disp(Reg::Rax, 8, Reg::Rcx);
    a.mov_rr(Reg::Rsp, Reg::Rbp);
    a.pop(Reg::Rbp);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();

    // === __rt_env_args() -> rax (Vec<String>) ===
    a.bind_label(rt.env_args);
    a.push(Reg::Rbx);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.push(Reg::R15);
    a.call_label(rt.vec_new);
    a.mov_rr(Reg::Rbx, Reg::Rax); // out vec
    a.mov_ri64(Reg::Rax, data.g_entry_rsp as i64);
    a.mov_load_disp(Reg::R12, Reg::Rax, 0); // entry_rsp
    a.mov_load_disp(Reg::R13, Reg::R12, 0); // argc
    a.lea_disp(Reg::R14, Reg::R12, 8); // argv[]
    a.xor_rr(Reg::R15, Reg::R15); // i
    let ea_loop = a.new_label();
    let ea_done = a.new_label();
    a.bind_label(ea_loop);
    a.cmp_rr(Reg::R15, Reg::R13);
    a.jcc(Cond::Ae, ea_done);
    a.mov_load_idx8(Reg::R12, Reg::R14, Reg::R15); // cstr = argv[i]
    a.call_label(rt.str_new);
    a.push(Reg::Rax); // save str_hdr
    a.mov_rr(Reg::Rcx, Reg::Rax); // str_hdr
    // copy NUL-terminated bytes from R12 into str_hdr
    let ea_ch_loop = a.new_label();
    let ea_ch_done = a.new_label();
    a.push(Reg::R15);
    a.xor_rr(Reg::R15, Reg::R15); // j
    a.bind_label(ea_ch_loop);
    a.movzx_r64_m8(Reg::Rsi, Reg::R12, Reg::R15);
    a.test_rr(Reg::Rsi, Reg::Rsi);
    a.jcc(Cond::E, ea_ch_done);
    a.mov_rr(Reg::Rdi, Reg::Rcx);
    a.push(Reg::Rcx);
    a.call_label(rt.str_push_byte);
    a.pop(Reg::Rcx);
    a.add_ri32(Reg::R15, 1);
    a.jmp(ea_ch_loop);
    a.bind_label(ea_ch_done);
    a.pop(Reg::R15);
    a.pop(Reg::Rsi); // str_hdr
    a.mov_rr(Reg::Rdi, Reg::Rbx); // out vec
    a.call_label(rt.vec_push);
    a.add_ri32(Reg::R15, 1);
    a.jmp(ea_loop);
    a.bind_label(ea_done);
    a.mov_rr(Reg::Rax, Reg::Rbx);
    a.pop(Reg::R15);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbx);
    a.ret();
}
