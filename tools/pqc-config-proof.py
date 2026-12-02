#!/usr/bin/env python3
"""Pass tokens from the checked-in HAProxy profile to the F* policy checker."""

import json
import sys
from pathlib import Path


def main():
    path = Path(sys.argv[1])
    lines = path.read_bytes().decode("ascii").split("\n")
    rows = []
    for line in lines:
        if "\\" in line or any((ord(char) < 32 and char != "\t") or ord(char) == 127 for char in line):
            raise ValueError("unsupported escape or control character in HAProxy configuration")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        rows.append("[" + "; ".join(json.dumps(word) for word in line.split()) + "]")

    print("module Tls.PqcConfig\n\nopen Tls.PqcEdge\n")
    print("let config : list (list string) = [\n  " + ";\n  ".join(rows) + "\n]\n")
    print("let checked_profile : proof:unit{read_profile config == Some expected_profile} =")
    print("  assert_norm (read_profile config == Some expected_profile);\n  ()\n")
    print("let shipped_policy (version:string) (candidate:exchange)")
    print("  : Lemma (permitted_on_config config version candidate <==>")
    print('      (version == "TLSv1.3" /\\ candidate == Full "X25519MLKEM768")) =')
    print("  public_exchange_requires_hybrid config checked_profile version candidate")


if __name__ == "__main__":
    main()
