use std::fs;
use std::io;
use std::path::Path;

pub const TEXT_BASE_VADDR: u64 = 0x40_0000;
pub const TEXT_FILE_OFFSET: usize = 0x1000;
pub const TEXT_VADDR: u64 = TEXT_BASE_VADDR + TEXT_FILE_OFFSET as u64;
pub const DATA_VADDR: u64 = 0x60_0000;

fn align_up(val: usize, align: usize) -> usize {
    (val + align - 1) & !(align - 1)
}

/// Choose the virtual address for the writable data segment given `.text` length.
pub fn data_vaddr_for_text(text_len: usize) -> u64 {
    let text_end = TEXT_BASE_VADDR + (TEXT_FILE_OFFSET + text_len) as u64;
    if text_end < DATA_VADDR {
        DATA_VADDR
    } else {
        align_up((text_end + 0x1000) as usize, 0x1000) as u64
    }
}

/// Emit a standalone, statically linked x86-64 Linux ELF64 executable.
///
/// Layout:
/// - Segment 0 (`PT_LOAD`, `PF_R | PF_X`): ELF headers at `0x400000`, `.text` at `0x401000`
/// - Segment 1 (`PT_LOAD`, `PF_R | PF_W`): `.rodata`/`.data` followed by `.bss` at `data_vaddr`
pub fn build_elf64(
    text: &[u8],
    rodata: &[u8],
    bss_size: usize,
    entry_offset: usize,
    data_vaddr: u64,
) -> Vec<u8> {
    let text_filesz = TEXT_FILE_OFFSET + text.len();
    let data_file_off = align_up(text_filesz, 0x1000);
    let total_size = data_file_off + rodata.len();

    let mut out = vec![0u8; total_size];

    let entry_vaddr = TEXT_VADDR + entry_offset as u64;

    // === Elf64_Ehdr (64 bytes) ===
    out[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    out[4] = 2; // ELFCLASS64
    out[5] = 1; // ELFDATA2LSB (little-endian)
    out[6] = 1; // EV_CURRENT
    out[7] = 0; // ELFOSABI_NONE (SYSV)
    // e_type = ET_EXEC (2)
    out[16..18].copy_from_slice(&2u16.to_le_bytes());
    // e_machine = EM_X86_64 (62)
    out[18..20].copy_from_slice(&62u16.to_le_bytes());
    // e_version = EV_CURRENT (1)
    out[20..24].copy_from_slice(&1u32.to_le_bytes());
    // e_entry
    out[24..32].copy_from_slice(&entry_vaddr.to_le_bytes());
    // e_phoff = 64
    out[32..40].copy_from_slice(&64u64.to_le_bytes());
    // e_shoff = 0 (no section headers needed by Linux kernel)
    out[40..48].copy_from_slice(&0u64.to_le_bytes());
    // e_flags = 0
    out[48..52].copy_from_slice(&0u32.to_le_bytes());
    // e_ehsize = 64
    out[52..54].copy_from_slice(&64u16.to_le_bytes());
    // e_phentsize = 56
    out[54..56].copy_from_slice(&56u16.to_le_bytes());
    // e_phnum = 2
    out[56..58].copy_from_slice(&2u16.to_le_bytes());

    // === Program Header 0: PT_LOAD RX (headers + .text) ===
    write_phdr(
        &mut out[64..120],
        1, // PT_LOAD
        5, // PF_R | PF_X
        0,
        TEXT_BASE_VADDR,
        text_filesz as u64,
        text_filesz as u64,
        0x1000,
    );

    // === Program Header 1: PT_LOAD RW (.rodata/.data + .bss) ===
    let data_filesz = rodata.len() as u64;
    let data_memsz = (rodata.len() + bss_size) as u64;
    write_phdr(
        &mut out[120..176],
        1, // PT_LOAD
        6, // PF_R | PF_W
        data_file_off as u64,
        data_vaddr,
        data_filesz,
        data_memsz,
        0x1000,
    );

    // Copy .text and .rodata/.data
    out[TEXT_FILE_OFFSET..TEXT_FILE_OFFSET + text.len()].copy_from_slice(text);
    out[data_file_off..data_file_off + rodata.len()].copy_from_slice(rodata);

    out
}

#[allow(clippy::too_many_arguments)]
fn write_phdr(
    dst: &mut [u8],
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) {
    dst[0..4].copy_from_slice(&p_type.to_le_bytes());
    dst[4..8].copy_from_slice(&p_flags.to_le_bytes());
    dst[8..16].copy_from_slice(&p_offset.to_le_bytes());
    dst[16..24].copy_from_slice(&p_vaddr.to_le_bytes());
    dst[24..32].copy_from_slice(&p_vaddr.to_le_bytes()); // p_paddr
    dst[32..40].copy_from_slice(&p_filesz.to_le_bytes());
    dst[40..48].copy_from_slice(&p_memsz.to_le_bytes());
    dst[48..56].copy_from_slice(&p_align.to_le_bytes());
}

pub fn write_executable(path: &Path, elf: &[u8]) -> io::Result<()> {
    fs::write(path, elf)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let perms = fs::Permissions::from_mode(0o755);
        fs::set_permissions(path, perms)?;
    }
    Ok(())
}
