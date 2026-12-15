"""Verify distributed SAQG manuscripts and optionally build local copies."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ("overview", "theory", "return", "clock", "scattering")


def verify():
    expected = {f"papers/{p}/{f}" for p in PAPERS for f in ("main.tex", "manuscript.pdf")}
    expected.update({"formal/SAQGChecks.lean", "formal/README.md"})
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        checksum, name = line.split("  ", 1)
        if name not in expected:
            raise SystemExit(f"Unexpected entry {name}")
        expected.remove(name)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != checksum:
            raise SystemExit(f"Checksum mismatch for {name}")
        print("OK", name)
    if expected:
        raise SystemExit(f"Missing checksums for {sorted(expected)}")


def build(paper):
    dest = ROOT / "build" / paper
    dest.mkdir(exist_ok=True, parents=True)
    command = ["pdflatex", "-no-shell-escape", "-halt-on-error",
               "-interaction=nonstopmode", "-output-directory=" + str(dest), "main.tex"]
    for number in range(1, 4):
        log = dest / f"pass-{number}.txt"
        with log.open("wb") as handle:
            result = subprocess.run(command, cwd=ROOT / "papers" / paper,
                                    stdout=handle, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(f"pdfLaTeX failed. See {log}")
    log = dest / "main.log"
    body = log.read_text(encoding="utf8", errors="replace")
    if re.search(r"undefined references|(?:Reference|Citation).*?undefined|multiply.defined", body, re.I):
        raise SystemExit(f"Check cross-references in {log}")
    print("Built", dest / "main.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", choices=(*PAPERS, "all"))
    parser.add_argument("--skip-check", action="store_true")
    args = parser.parse_args()
    if not args.skip_check:
        verify()
    if args.build:
        for name in (PAPERS if args.build == "all" else (args.build,)):
            build(name)
