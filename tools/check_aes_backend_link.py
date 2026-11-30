#!/usr/bin/env python3
"""Check the AES feature-state boundary of an x86-64 server PIE."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import re
import subprocess


FEATURES = ("aesni", "pclmulqdq", "sse", "avx", "movbe")
PREFIX = "EverCrypt_AutoConfig2_"
INIT = PREFIX + "init"
GETTERS = {PREFIX + "has_" + feature for feature in FEATURES}
WRAPPERS = ("EverCrypt_AEAD_encrypt_expand_aes128_gcm",
            "EverCrypt_AEAD_decrypt_expand_aes128_gcm")
DISABLE = PREFIX + "disable_"
STARTUP_CLOSURE = "secure_web_server4core21aes_backend_available"


@dataclass(frozen=True)
class Symbol:
    name: str
    start: int
    size: int
    kind: str
    binding: str
    section: str

    def contains(self, address):
        return self.start <= address < self.start + self.size


def symbols(output):
    for line in output.splitlines():
        fields = line.split()
        if len(fields) >= 8 and fields[0][:-1].isdigit() and fields[0].endswith(":"):
            _, value, size, kind, binding, _, section, name = fields[:8]
            yield Symbol(name, int(value, 16), int(size), kind, binding, section)


def relative_relocations(output):
    for line in output.splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[2] == "R_X86_64_RELATIVE":
            yield int(fields[0], 16), int(fields[3], 16)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(binary, readelf, objdump):
    table = list(symbols(subprocess.check_output([readelf, "-Ws", binary], text=True)))
    flag_names = {"cpu_has_" + feature for feature in FEATURES}
    required = flag_names | GETTERS | set(WRAPPERS) | {INIT}
    by_name = {entry.name: entry for entry in table}
    require(required <= by_name.keys(), "linked symbol table is missing the AES backend or its flags")
    require(not any(entry.name.startswith(DISABLE) for entry in table), "an AutoConfig disabler is linked")
    dynamic = symbols(subprocess.check_output([readelf, "-W", "--dyn-syms", binary], text=True))
    require(not any(entry.name in required or entry.name.startswith(DISABLE) for entry in dynamic),
            "a backend symbol is dynamically visible")
    require(all(by_name[name].kind == "FUNC" and by_name[name].section.isdigit()
                for name in required - flag_names), "a backend function lacks a linked definition")

    flags = {by_name[name].start: name for name in flag_names}
    sections = subprocess.check_output([readelf, "-WS", binary], text=True)
    bss = re.search(r"^\s*\[\s*(\d+)\]\s+\.bss\s+NOBITS\s", sections, re.MULTILINE)
    require(len(flags) == len(FEATURES) and
            bss and all(by_name[name].kind == "OBJECT" and by_name[name].binding == "LOCAL"
                        and by_name[name].size == 1 and by_name[name].section == bss[1]
                        for name in flag_names),
            "the five features lack distinct zero-initialized private byte objects")

    got = re.search(r"^\s*\[\s*\d+\]\s+\.got\s+PROGBITS\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)",
                    sections, re.MULTILINE)
    require(got, "linked executable has no global offset table")
    got_start, got_size = (int(field, 16) for field in got.groups())
    functions = {by_name[name].start: name for name in GETTERS | {INIT}}
    # The Rust calls use GOT slots. The vendor code can also call directly.
    targets = functions.copy()
    for slot, value in relative_relocations(subprocess.check_output([readelf, "-Wr", binary], text=True)):
        require(value not in flags, "a private feature byte has an address in the relocation table")
        if value in functions:
            require(got_start <= slot and slot + 8 <= got_start + got_size,
                    f"address of {functions[value]} is stored outside the GOT")
            targets[slot] = functions[value]

    refs = defaultdict(set)
    stores = set()
    reads = set()
    pattern = re.compile(r"^\s*([0-9a-f]+):\s*(.+)")
    target_operand = re.compile(r"\s([0-9a-f]+)\s+<")
    memory = r"-?(?:0x[0-9a-f]+|0)\(%rip\)"
    for line in subprocess.check_output([objdump, "-d", "-w", "--no-show-raw-insn", binary],
                                        text=True).splitlines():
        match = pattern.match(line)
        operand = target_operand.search(match[2]) if match else None
        if not operand:
            continue
        address = int(match[1], 16)
        target = int(operand[1], 16)
        instruction = match[2].split("#", 1)[0].rstrip()
        if target in targets:
            require(instruction.split()[0] in {"call", "jmp"},
                    f"address of {targets[target]} escapes at {address:x}")
            refs[targets[target]].add(address)
        if target not in flags:
            continue
        if re.fullmatch(r"movb\s+\$0x1," + memory, instruction):
            require(by_name[INIT].contains(address), f"{flags[target]} is written outside initialization")
            stores.add(target)
        else:
            require(re.fullmatch(r"movzbl\s+" + memory + r",%[a-z0-9]+", instruction),
                    f"unexpected direct access to {flags[target]} at {address:x}")
            getter = PREFIX + "has_" + flags[target].removeprefix("cpu_has_")
            if by_name[getter].contains(address):
                reads.add(target)
    require(stores == reads == flags.keys(), "initialization and the feature getters must reference all five bytes")

    startup = [entry for entry in table if entry.kind == "FUNC" and STARTUP_CLOSURE in entry.name
               and "once_lock" in entry.name and "get_or_init" in entry.name]
    require(refs[INIT] and all(any(owner.contains(address) for owner in startup) for address in refs[INIT]),
            "initializer references must be present only in the Rust OnceLock startup closure")
    for name in WRAPPERS:
        require(all(any(by_name[name].contains(address) for address in refs[getter]) for getter in GETTERS),
                f"{name} does not reference every linked feature getter")
    print(f"{binary}: five private feature bytes, {len(refs[INIT])} startup references, both AES dispatches")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--readelf", default="readelf")
    parser.add_argument("--objdump", default="objdump")
    parser.add_argument("binary", nargs="+")
    args = parser.parse_args()
    for binary in args.binary:
        try:
            check(binary, args.readelf, args.objdump)
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            parser.exit(1, f"{binary}: {error}\n")


if __name__ == "__main__":
    main()
