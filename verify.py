"""Remote kernel and axiom audit; no Prove2Me request and no external upload."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
pin = "0df444a360eaa60ab8c11dca51a86af692955474"
tc = "leanprover/lean4:v4.33.1"
expected = json.loads((root / "source_hashes.json").read_text(encoding="utf-8"))
for name, digest in expected.items():
    if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
        sys.exit(f"Source changed: {name}")
names = json.loads((root / "theorems.json").read_text(encoding="utf-8"))
files = ["LaneEmdenPhasePlane.lean", "LaneEmdenBarrier.lean", "LaneEmdenCrossings.lean"]
actual = []
imports = set()
for name in files:
    src = (root / name).read_text(encoding="utf-8")
    actual += ["LaneEmdenRobin." + n for n in re.findall(r"^theorem (\w+)", src, re.M)]
    imports.update(re.findall(r"^import (Mathlib\.\S+)", src, re.M))
    if re.search(r"\b(?:sorry|admit|sorryAx|axiom)\b", src):
        sys.exit(f"Unexpected placeholder or axiom in {name}")
if actual != names or len(set(names)) != len(names):
    sys.exit("Theorem inventory mismatch")
if (root / "lean-toolchain").read_text().strip() != tc:
    sys.exit("Toolchain mismatch")
with (root / "verification.txt").open("w", encoding="utf-8") as log:
    def out(line):
        print(line, flush=True)
        log.write(line + "\n")
        log.flush()
    def run(*args):
        out("COMMAND: " + " ".join(args))
        lines = []
        with subprocess.Popen(args, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8", errors="replace") as process:
            for line in process.stdout:
                line = line.rstrip("\r\n")
                out(line)
                lines.append(line)
            code = process.wait()
        if code:
            sys.exit(code)
        return "\n".join(lines)
    run("elan", "run", tc, "lean", "--version")
    run("elan", "run", tc, "lake", "exe", "cache", "get", *sorted(imports))
    revision = run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").strip()
    if revision != pin:
        sys.exit("Mathlib revision mismatch")
    run("elan", "run", tc, "lake", "build")
    result = run("elan", "run", tc, "lake", "env", "lean", "Audit.lean")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", result)
        if not m:
            if f"'{name}' does not depend on any axioms" in result:
                continue
            sys.exit("Missing audit: " + name)
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not used <= allowed:
            sys.exit(f"Unexpected axioms for {name}: {used}")
    out(f"VERIFICATION SUCCESS: {len(names)} theorems compiled and axiom-audited.")
    out("Scope: conditional phase-plane result only; no PDE existence or symmetry-breaking claim.")
