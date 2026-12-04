// Kani proofs of the post-startup confinement policy.
//
// The seccomp proof interprets the generated classic BPF program the way the
// kernel does after accepting it, over every possible `struct seccomp_data`.
// The specification below spells out uapi values as literals so that it does
// not inherit a mistake from the `libc` crate constants the program uses.
#![cfg(target_arch = "x86_64")]

use super::*;

// include/uapi/linux/audit.h, include/uapi/linux/seccomp.h
const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
const RET_KILL_PROCESS: u32 = 0x8000_0000;
const RET_ALLOW: u32 = 0x7fff_0000;
// include/uapi/linux/bpf_common.h, include/uapi/linux/filter.h
const LD_W_ABS: u16 = 0x00 | 0x00 | 0x20;
const JMP_JEQ_K: u16 = 0x05 | 0x10 | 0x00;
const RET_K: u16 = 0x06 | 0x00;
const BPF_MAXINSNS: usize = 4096;
// struct seccomp_data { int nr; __u32 arch; __u64 instruction_pointer; __u64 args[6]; }
const SECCOMP_DATA_WORDS: usize = 16;

/// arch/x86/entry/syscalls/syscall_64.tbl: the calls the serving loop needs.
const SPEC_ALLOWED: [(i32, &str); 22] = [
    (0, "read"),
    (1, "write"),
    (3, "close"),
    (9, "mmap"),
    (11, "munmap"),
    (12, "brk"),
    (14, "rt_sigprocmask"),
    (15, "rt_sigreturn"),
    (20, "writev"),
    (25, "mremap"),
    (28, "madvise"),
    (48, "shutdown"),
    (54, "setsockopt"),
    (60, "exit"),
    (201, "time"),
    (228, "clock_gettime"),
    (231, "exit_group"),
    (232, "epoll_wait"),
    (233, "epoll_ctl"),
    (281, "epoll_pwait"),
    (288, "accept4"),
    (318, "getrandom"),
];

/// Calls that would open files, create or connect sockets, start programs,
/// inspect other processes, duplicate descriptors, change protections, or
/// alter the sandbox. Each must kill the process.
const SPEC_DENIED: [(i32, &str); 40] = [
    (2, "open"),
    (4, "stat"),
    (10, "mprotect"),
    (16, "ioctl"),
    (32, "dup"),
    (33, "dup2"),
    (41, "socket"),
    (42, "connect"),
    (43, "accept"),
    (44, "sendto"),
    (45, "recvfrom"),
    (49, "bind"),
    (50, "listen"),
    (53, "socketpair"),
    (56, "clone"),
    (57, "fork"),
    (58, "vfork"),
    (59, "execve"),
    (62, "kill"),
    (72, "fcntl"),
    (85, "creat"),
    (101, "ptrace"),
    (157, "prctl"),
    (165, "mount"),
    (257, "openat"),
    (272, "unshare"),
    (292, "dup3"),
    (308, "setns"),
    (310, "process_vm_readv"),
    (311, "process_vm_writev"),
    (317, "seccomp"),
    (319, "memfd_create"),
    (321, "bpf"),
    (322, "execveat"),
    (323, "userfaultfd"),
    (425, "io_uring_setup"),
    (434, "pidfd_open"),
    (435, "clone3"),
    (437, "openat2"),
    (438, "pidfd_getfd"),
];

fn spec_allows(nr: i32) -> bool {
    let mut i = 0;
    while i < SPEC_ALLOWED.len() {
        if SPEC_ALLOWED[i].0 == nr {
            return true;
        }
        i += 1;
    }
    false
}

/// The checks `bpf_check_classic` and `seccomp_check_filter` apply before
/// installing a program, restricted to the three opcodes this policy needs.
/// Any program accepted here is accepted by the kernel.
fn kernel_accepts(program: &[libc::sock_filter]) -> bool {
    if program.is_empty() || program.len() > BPF_MAXINSNS {
        return false;
    }
    let mut pc = 0;
    while pc < program.len() {
        let insn = program[pc];
        match insn.code {
            LD_W_ABS => {
                if insn.k as usize >= 4 * SECCOMP_DATA_WORDS || insn.k & 3 != 0 {
                    return false;
                }
            }
            JMP_JEQ_K => {
                if pc + insn.jt as usize + 1 >= program.len()
                    || pc + insn.jf as usize + 1 >= program.len()
                {
                    return false;
                }
            }
            RET_K => {}
            _ => return false,
        }
        pc += 1;
    }
    program[program.len() - 1].code == RET_K
}

/// Classic BPF evaluation as seccomp runs it: A starts at zero, loads read a
/// native-endian 32-bit word of `seccomp_data`, and jumps are forward only.
fn run(program: &[libc::sock_filter], data: &[u32; SECCOMP_DATA_WORDS]) -> u32 {
    let mut acc: u32 = 0;
    let mut pc = 0;
    loop {
        // kernel_accepts guarantees every reachable pc is in range.
        let insn = program[pc];
        match insn.code {
            LD_W_ABS => {
                acc = data[insn.k as usize / 4];
                pc += 1;
            }
            JMP_JEQ_K => {
                let offset = if acc == insn.k { insn.jt } else { insn.jf };
                pc += 1 + offset as usize;
            }
            RET_K => return insn.k,
            _ => unreachable!(),
        }
    }
}

#[kani::proof]
#[kani::unwind(50)]
fn seccomp_program_is_accepted_and_bounded() {
    let program = seccomp_filter();
    assert!(kernel_accepts(&program));
    // seccomp() passes the length as the u16 `sock_fprog.len`.
    assert!(program.len() <= u16::MAX as usize);
    assert_eq!(program.len(), 4 + 2 * SPEC_ALLOWED.len() + 1);
}

/// The verdict on every syscall: ALLOW exactly for native x86-64 calls whose
/// number is listed, KILL_PROCESS for everything else. This covers foreign
/// architectures, x32 numbers (bit 30 set), negative numbers, and every
/// argument and instruction-pointer value.
#[kani::proof]
#[kani::unwind(50)]
fn seccomp_verdict_matches_the_allowlist() {
    let program = seccomp_filter();
    kani::assume(kernel_accepts(&program));
    let data: [u32; SECCOMP_DATA_WORDS] = kani::any();
    let nr = data[0] as i32;
    let arch = data[1];
    let verdict = run(&program, &data);
    if arch == AUDIT_ARCH_X86_64 && spec_allows(nr) {
        assert_eq!(verdict, RET_ALLOW);
    } else {
        assert_eq!(verdict, RET_KILL_PROCESS);
    }
}

/// The source allowlist names exactly the specified calls, and the denied
/// table is disjoint from it, so each denied call kills the process.
#[kani::proof]
#[kani::unwind(30)]
fn allowlist_matches_the_specification() {
    assert_eq!(ALLOWED_SYSCALLS.len(), SPEC_ALLOWED.len());
    let i: usize = kani::any();
    kani::assume(i < ALLOWED_SYSCALLS.len());
    let nr = ALLOWED_SYSCALLS[i];
    assert!(nr >= 0 && nr <= i32::MAX as libc::c_long);
    assert!(spec_allows(nr as i32));
    // Distinct entries plus equal lengths make the two sets equal.
    let j: usize = kani::any();
    kani::assume(j < ALLOWED_SYSCALLS.len() && j != i);
    assert_ne!(ALLOWED_SYSCALLS[j], nr);

    let d: usize = kani::any();
    kani::assume(d < SPEC_DENIED.len());
    assert!(!spec_allows(SPEC_DENIED[d].0));
}

#[kani::proof]
fn seccomp_data_layout_matches_the_kernel() {
    assert_eq!(offset_of!(SeccompData, nr), 0);
    assert_eq!(offset_of!(SeccompData, arch), 4);
    assert_eq!(AUDIT_ARCH, AUDIT_ARCH_X86_64);
    assert_eq!(libc::SECCOMP_RET_ALLOW, RET_ALLOW);
    assert_eq!(libc::SECCOMP_RET_KILL_PROCESS, RET_KILL_PROCESS);
}

// include/uapi/linux/landlock.h: filesystem rights by the ABI that added them.
const FS_RIGHTS_ABI1: u64 = (1 << 13) - 1; // EXECUTE through MAKE_SYM
const FS_REFER: u64 = 1 << 13; // ABI 2
const FS_TRUNCATE: u64 = 1 << 14; // ABI 3
const FS_IOCTL_DEV: u64 = 1 << 15; // ABI 5
const NET_BIND_TCP: u64 = 1 << 0; // ABI 4
const NET_CONNECT_TCP: u64 = 1 << 1; // ABI 4

/// Every right a given ABI defines is handled, so the empty ruleset denies
/// it. The advertised size includes the network field only on ABIs that
/// define it. ABI 6 adds IPC scopes, which this policy does not request.
#[kani::proof]
fn landlock_ruleset_handles_every_defined_right() {
    let abi: libc::c_long = kani::any();
    kani::assume(abi >= 1);
    let (ruleset, size) = landlock_ruleset(abi);
    let mut fs = FS_RIGHTS_ABI1;
    if abi >= 2 {
        fs |= FS_REFER;
    }
    if abi >= 3 {
        fs |= FS_TRUNCATE;
    }
    if abi >= 5 {
        fs |= FS_IOCTL_DEV;
    }
    assert_eq!(ruleset.fs, fs);
    if abi >= 4 {
        assert_eq!(ruleset.net, NET_BIND_TCP | NET_CONNECT_TCP);
        assert_eq!(size, 16);
    } else {
        assert_eq!(size, 8);
    }
    // struct landlock_ruleset_attr { __u64 handled_access_fs; __u64 handled_access_net; ... }
    assert_eq!(offset_of!(LandlockRuleset, fs), 0);
    assert_eq!(offset_of!(LandlockRuleset, net), 8);
}
