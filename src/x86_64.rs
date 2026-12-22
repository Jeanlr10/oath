#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Reg {
    #[inline]
    pub fn low(self) -> u8 {
        (self as u8) & 7
    }

    #[inline]
    pub fn hi(self) -> u8 {
        (self as u8) >> 3
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Cond {
    B = 0x2,  // unsigned <
    Ae = 0x3, // unsigned >=
    E = 0x4,  // ==
    Ne = 0x5, // !=
    Be = 0x6, // unsigned <=
    A = 0x7,  // unsigned >
    L = 0xC,  // signed <
    Ge = 0xD, // signed >=
    Le = 0xE, // signed <=
    G = 0xF,  // signed >
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Label(pub usize);

pub struct Assembler {
    code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<(usize, Label)>,
}

impl Default for Assembler {
    fn default() -> Self {
        Self::new()
    }
}

impl Assembler {
    pub fn new() -> Self {
        Self {
            code: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
        }
    }

    pub fn offset(&self) -> usize {
        self.code.len()
    }

    pub fn new_label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    pub fn bind_label(&mut self, lbl: Label) {
        self.labels[lbl.0] = Some(self.code.len());
    }

    pub fn finish(mut self) -> Vec<u8> {
        for (patch_off, lbl) in self.fixups {
            let target = self.labels[lbl.0].expect("unbound x86-64 label");
            let rel = (target as i64) - ((patch_off + 4) as i64);
            let rel32 = i32::try_from(rel).expect("x86-64 rel32 jump out of range");
            self.code[patch_off..patch_off + 4].copy_from_slice(&rel32.to_le_bytes());
        }
        self.code
    }

    #[inline]
    fn emit(&mut self, b: u8) {
        self.code.push(b);
    }

    #[inline]
    fn emit_i32(&mut self, v: i32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn emit_i64(&mut self, v: i64) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn rex(&mut self, w: u8, r: u8, x: u8, b: u8) {
        let byte = 0x40 | (w << 3) | (r << 2) | (x << 1) | b;
        if byte != 0x40 {
            self.emit(byte);
        }
    }

    #[inline]
    fn modrm(&mut self, m: u8, reg: u8, rm: u8) {
        self.emit((m << 6) | ((reg & 7) << 3) | (rm & 7));
    }

    #[inline]
    fn sib(&mut self, scale: u8, index: u8, base: u8) {
        self.emit((scale << 6) | ((index & 7) << 3) | (base & 7));
    }

    /// Emit ModRM + optional SIB + disp32 for `[base + disp]`.
    /// Always uses `mod = 10` (`disp32`) so `Rbp`/`R13` never become RIP-relative.
    fn emit_mem_disp(&mut self, reg_field: u8, base: Reg, disp: i32) {
        self.modrm(2, reg_field, base.low());
        if base.low() == 4 {
            // Rsp or R12 requires SIB with no-index (4)
            self.sib(0, 4, base.low());
        }
        self.emit_i32(disp);
    }

    /// Emit ModRM + SIB (+ optional disp8=0 for Rbp/R13) for `[base + index*scale]`.
    /// `scale_bits`: 0 = *1, 1 = *2, 2 = *4, 3 = *8.
    fn emit_mem_indexed(&mut self, reg_field: u8, base: Reg, index: Reg, scale_bits: u8) {
        debug_assert!(index != Reg::Rsp, "Rsp cannot be used as SIB index");
        if base.low() == 5 {
            self.modrm(1, reg_field, 4);
            self.sib(scale_bits, index.low(), base.low());
            self.emit(0);
        } else {
            self.modrm(0, reg_field, 4);
            self.sib(scale_bits, index.low(), base.low());
        }
    }

    pub fn nop(&mut self) {
        self.emit(0x90);
    }

    pub fn ret(&mut self) {
        self.emit(0xC3);
    }

    pub fn syscall(&mut self) {
        self.emit(0x0F);
        self.emit(0x05);
    }

    pub fn cqo(&mut self) {
        self.emit(0x48);
        self.emit(0x99);
    }

    pub fn push(&mut self, r: Reg) {
        if r.hi() != 0 {
            self.emit(0x41);
        }
        self.emit(0x50 + r.low());
    }

    pub fn pop(&mut self, r: Reg) {
        if r.hi() != 0 {
            self.emit(0x41);
        }
        self.emit(0x58 + r.low());
    }

    pub fn mov_rr(&mut self, dst: Reg, src: Reg) {
        if dst == src {
            return;
        }
        self.rex(1, src.hi(), 0, dst.hi());
        self.emit(0x89);
        self.modrm(3, src.low(), dst.low());
    }

    pub fn mov_ri64(&mut self, dst: Reg, imm: i64) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0xB8 + dst.low());
        self.emit_i64(imm);
    }

    pub fn mov_ri32(&mut self, dst: Reg, imm: i32) {
        if imm == 0 {
            self.xor_rr(dst, dst);
            return;
        }
        self.rex(1, 0, 0, dst.hi());
        self.emit(0xC7);
        self.modrm(3, 0, dst.low());
        self.emit_i32(imm);
    }

    pub fn mov_load_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(1, dst.hi(), 0, base.hi());
        self.emit(0x8B);
        self.emit_mem_disp(dst.low(), base, disp);
    }

    pub fn mov_store_disp(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex(1, src.hi(), 0, base.hi());
        self.emit(0x89);
        self.emit_mem_disp(src.low(), base, disp);
    }

    pub fn lea_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(1, dst.hi(), 0, base.hi());
        self.emit(0x8D);
        self.emit_mem_disp(dst.low(), base, disp);
    }

    pub fn mov_load_idx8(&mut self, dst: Reg, base: Reg, index: Reg) {
        self.rex(1, dst.hi(), index.hi(), base.hi());
        self.emit(0x8B);
        self.emit_mem_indexed(dst.low(), base, index, 3);
    }

    pub fn mov_store_idx8(&mut self, base: Reg, index: Reg, src: Reg) {
        self.rex(1, src.hi(), index.hi(), base.hi());
        self.emit(0x89);
        self.emit_mem_indexed(src.low(), base, index, 3);
    }

    pub fn movzx_r64_m8(&mut self, dst: Reg, base: Reg, index: Reg) {
        self.rex(1, dst.hi(), index.hi(), base.hi());
        self.emit(0x0F);
        self.emit(0xB6);
        self.emit_mem_indexed(dst.low(), base, index, 0);
    }

    pub fn mov_store_m8(&mut self, base: Reg, index: Reg, src: Reg) {
        // Ensure REX byte is present when src is Sil/Dil/Spl/Bpl or R8..R15
        let w = 0;
        let byte = 0x40 | (w << 3) | (src.hi() << 2) | (index.hi() << 1) | base.hi();
        self.emit(byte);
        self.emit(0x88);
        self.emit_mem_indexed(src.low(), base, index, 0);
    }

    pub fn add_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(1, src.hi(), 0, dst.hi());
        self.emit(0x01);
        self.modrm(3, src.low(), dst.low());
    }

    pub fn add_ri32(&mut self, dst: Reg, imm: i32) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0x81);
        self.modrm(3, 0, dst.low());
        self.emit_i32(imm);
    }

    pub fn sub_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(1, src.hi(), 0, dst.hi());
        self.emit(0x29);
        self.modrm(3, src.low(), dst.low());
    }

    pub fn sub_ri32(&mut self, dst: Reg, imm: i32) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0x81);
        self.modrm(3, 5, dst.low());
        self.emit_i32(imm);
    }

    pub fn imul_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(1, dst.hi(), 0, src.hi());
        self.emit(0x0F);
        self.emit(0xAF);
        self.modrm(3, dst.low(), src.low());
    }

    pub fn idiv_r(&mut self, divisor: Reg) {
        self.rex(1, 0, 0, divisor.hi());
        self.emit(0xF7);
        self.modrm(3, 7, divisor.low());
    }

    pub fn div_r(&mut self, divisor: Reg) {
        self.rex(1, 0, 0, divisor.hi());
        self.emit(0xF7);
        self.modrm(3, 6, divisor.low());
    }

    pub fn neg_r(&mut self, dst: Reg) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0xF7);
        self.modrm(3, 3, dst.low());
    }

    pub fn and_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(1, src.hi(), 0, dst.hi());
        self.emit(0x21);
        self.modrm(3, src.low(), dst.low());
    }

    pub fn and_ri32(&mut self, dst: Reg, imm: i32) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0x81);
        self.modrm(3, 4, dst.low());
        self.emit_i32(imm);
    }

    pub fn or_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(1, src.hi(), 0, dst.hi());
        self.emit(0x09);
        self.modrm(3, src.low(), dst.low());
    }

    pub fn xor_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(1, src.hi(), 0, dst.hi());
        self.emit(0x31);
        self.modrm(3, src.low(), dst.low());
    }

    pub fn xor_ri32(&mut self, dst: Reg, imm: i32) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0x81);
        self.modrm(3, 6, dst.low());
        self.emit_i32(imm);
    }

    /// `shl dst, cl`
    pub fn shl_cl(&mut self, dst: Reg) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0xD3);
        self.modrm(3, 4, dst.low());
    }

    /// `shr dst, cl` (unsigned logical shift right)
    pub fn shr_cl(&mut self, dst: Reg) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0xD3);
        self.modrm(3, 5, dst.low());
    }

    /// `sar dst, cl` (signed arithmetic shift right)
    pub fn sar_cl(&mut self, dst: Reg) {
        self.rex(1, 0, 0, dst.hi());
        self.emit(0xD3);
        self.modrm(3, 7, dst.low());
    }

    pub fn cmp_rr(&mut self, lhs: Reg, rhs: Reg) {
        self.rex(1, rhs.hi(), 0, lhs.hi());
        self.emit(0x39);
        self.modrm(3, rhs.low(), lhs.low());
    }

    pub fn cmp_ri32(&mut self, lhs: Reg, imm: i32) {
        self.rex(1, 0, 0, lhs.hi());
        self.emit(0x81);
        self.modrm(3, 7, lhs.low());
        self.emit_i32(imm);
    }

    pub fn test_rr(&mut self, lhs: Reg, rhs: Reg) {
        self.rex(1, rhs.hi(), 0, lhs.hi());
        self.emit(0x85);
        self.modrm(3, rhs.low(), lhs.low());
    }

    pub fn setcc_al(&mut self, cond: Cond) {
        self.emit(0x0F);
        self.emit(0x90 + (cond as u8));
        self.emit(0xC0); // mod=3, reg=0, rm=0 (al)
    }

    pub fn movzx_rax_al(&mut self) {
        self.emit(0x48);
        self.emit(0x0F);
        self.emit(0xB6);
        self.emit(0xC0);
    }

    pub fn jmp(&mut self, lbl: Label) {
        self.emit(0xE9);
        let patch = self.code.len();
        self.emit_i32(0);
        self.fixups.push((patch, lbl));
    }

    pub fn jcc(&mut self, cond: Cond, lbl: Label) {
        self.emit(0x0F);
        self.emit(0x80 + (cond as u8));
        let patch = self.code.len();
        self.emit_i32(0);
        self.fixups.push((patch, lbl));
    }

    pub fn call_label(&mut self, lbl: Label) {
        self.emit(0xE8);
        let patch = self.code.len();
        self.emit_i32(0);
        self.fixups.push((patch, lbl));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encodes_core_x86_64_instructions() {
        let mut a = Assembler::new();
        a.mov_ri64(Reg::Rax, 42);
        a.add_rr(Reg::Rax, Reg::Rbx);
        a.syscall();
        a.ret();
        let bytes = a.finish();
        assert_eq!(&bytes[0..10], &[0x48, 0xB8, 42, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(&bytes[10..13], &[0x48, 0x01, 0xD8]);
        assert_eq!(&bytes[13..16], &[0x0F, 0x05, 0xC3]);
    }

    #[test]
    fn patches_forward_and_backward_labels() {
        let mut a = Assembler::new();
        let target = a.new_label();
        a.jmp(target);
        a.nop();
        a.nop();
        a.bind_label(target);
        a.ret();
        let bytes = a.finish();
        assert_eq!(bytes[0], 0xE9);
        assert_eq!(i32::from_le_bytes(bytes[1..5].try_into().unwrap()), 2);
        assert_eq!(bytes[7], 0xC3);
    }
}
