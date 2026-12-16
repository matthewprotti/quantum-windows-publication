"""Replay selected calculations for version 1.0. Lean has a separate build."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def verify_hashes(directory: Path) -> None:
    seen = set()
    for row in (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        path = directory / name
        if (name in seen or not path.resolve().is_relative_to(directory)
                or path.is_symlink() or not path.is_file()):
            raise ValueError(f"Invalid manifest entry {name}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch in {name}")
        seen.add(name)
    if not seen:
        raise ValueError("Missing entries")
    print(f"Verified {len(seen)} files in {directory.name}", flush=True)


def run(*argv: str) -> str:
    out = subprocess.check_output(argv, cwd=ROOT, text=True)
    print(f"Passed {argv[2] if argv[0] == sys.executable else Path(argv[0]).name}", flush=True)
    return out


def python_checks() -> None:
    for name in ("checks/check_H5", "checks/check_edges", "checks/forward",
                 "checks/transfer", "round3_checks/finite_time_rank_check",
                 "round3_checks/second_impl_rank_check"):
        run(sys.executable, "-B", name + ".py")
    for program, record in [("contrast", "control"), ("make_data", "observations")]:
        out = run(sys.executable, "-B", f"checks/{program}.py",
                  "checks/generated_certificates.tex")
        if json.loads(out) != json.loads((ROOT / f"checks/{record}.json").read_text()):
            raise ValueError(f"Changed result for {program}")


def cpp_checks() -> None:
    cxx = shutil.which("c++")
    if not cxx:
        raise RuntimeError("The full check requires a C++17 compiler named c++")
    with tempfile.TemporaryDirectory() as tmp:
        for name, reference in [("check_H3", "four-site"), ("check_H4", "cyclic")]:
            exe = str(Path(tmp) / name)
            subprocess.run([cxx, "-O3", "-std=c++17", f"checks/{name}.cpp", "-o", exe],
                           cwd=ROOT, check=True)
            out = run(exe)
            expected = (ROOT / "checks" / (reference + ".txt")).read_text()
            if out.split() != expected.split():
                raise ValueError(f"Unexpected census in {name}\n{out}")
            print(out.strip())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hash-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    for folder in [ROOT, ROOT / "frozen"]:
        verify_hashes(folder)
    if not args.hash_only:
        python_checks()
        cpp_checks()
        print("Selected calculations passed. Lean requires the separate proof build.")


if __name__ == "__main__":
    main()
