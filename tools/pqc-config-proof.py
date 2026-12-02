#!/usr/bin/env python3
"""Pass tokens from the checked-in edge and origin profiles to F*."""

import json
import sys
from pathlib import Path


def emit_tokens(name, config):
    rows = []
    for line in config.split("\n"):
        if "\\" in line or any((ord(char) < 32 and char != "\t") or ord(char) == 127 for char in line):
            raise ValueError("unsupported escape or control character in deployment configuration")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        rows.append("[" + "; ".join(json.dumps(word) for word in line.split()) + "]")
    print(f"let {name} : list (list string) = [\n  " + ";\n  ".join(rows) + "\n]\n")


def main():
    edge = Path(sys.argv[1]).read_bytes().decode("ascii")
    origin = Path(sys.argv[2]).read_bytes().decode("ascii")

    print("module Tls.PqcConfig\n\nopen Tls.PqcEdge\n")
    emit_tokens("config", edge)
    emit_tokens("origin", origin)
    print("let checked_profile : proof:unit{read_profile config == Some expected_profile} =")
    print("  assert_norm (read_profile config == Some expected_profile);\n  ()\n")
    print("let shipped_policy (version:string) (candidate:exchange)")
    print("  : Lemma (permitted_on_config config version candidate <==>")
    print('      (version == "TLSv1.3" /\\ candidate == Full "X25519MLKEM768")) =')
    print("  public_exchange_requires_hybrid config checked_profile version candidate")
    print("\nlet shipped_origin () : Lemma (backend_address config == origin_tls_address origin /\\")
    print('    origin_tls_address origin == Some "127.0.0.1:8443") =')
    print("  assert_norm (origin == origin_drop_in_tokens);")
    print("  origin_matches_backend config origin checked_profile ()")


if __name__ == "__main__":
    main()
