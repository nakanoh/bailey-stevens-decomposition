#!/usr/bin/env python3
"""Rebuild the project, check the finite data and audit every public theorem."""

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
NS = "TightHamiltonDecomposition."
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MATHLIB_TREE = "f8c281a14c5ee297d2c5ca1774d929741d174c20c12b66c42da96a33cd6249a6"
DEFINITIONS = "681be992f886640db981f5efef542a2a0940f40b6135fd2a84f9f9777990a8a4"
SEEDS = "0faa0e128cb5148e805a5678b95a4b6d6c95f4cd81d96a80b25f75151977da28"
MODULES = ["Definitions", "Counting", "Checker", "Seeds", "Complement",
           "Collisions", "Instances", "Classification"]


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL " + message)


def run(*args):
    print("$", *args, flush=True)
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace")
    print(proc.stdout, end="", flush=True)
    require(proc.returncode == 0, f"{args[0]} exited with {proc.returncode}")
    require(not re.search(r"\b(?:warning|error)(?:\([^)]*\))?:", proc.stdout, re.I),
            "unexpected diagnostic")
    return proc.stdout


def text(path):
    return Path(path).read_text(encoding="utf-8")


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def mathlib_digest(path):
    files = [path / name for name in
             ("lake-manifest.json", "lakefile.lean", "lean-toolchain", "Mathlib.lean")]
    files.extend(sorted((path / "Mathlib").rglob("*.lean")))
    h = hashlib.sha256()
    for f in files:
        h.update(f.relative_to(path).as_posix().encode() + b"\0")
        h.update(hashlib.sha256(f.read_bytes().replace(b"\r\n", b"\n")).digest())
    return len(files), h.hexdigest()


def versions():
    require(text("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "toolchain")
    require("version 4.36.0," in run("lean", "--version"), "Lean version")
    manifest = json.loads(text("lake-manifest.json"))
    pin, = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(pin["rev"] == MATHLIB and pin["inputRev"] == "v4.36.0", "Mathlib pin")
    print(f"Mathlib v4.36.0 at {MATHLIB}")
    build = run("lake", "--wfail", "build")
    require("Build completed successfully" in build, "missing build success")
    run("lake", "build", "Challenge")
    overrides = Path(".lake/package-overrides.json")
    source = Path(manifest["packagesDir"]) / "mathlib"
    if overrides.exists():
        for p in json.loads(text(overrides))["packages"]:
            if p["name"] == "mathlib":
                require(p["type"] == "path", "unrecognized Mathlib override")
                source = Path(p["dir"])
                print("Local Mathlib cache selected by Lake package overrides.")
    require(source.is_dir(), "Mathlib sources missing")
    count, digest = mathlib_digest(source)
    print(f"Mathlib source comparison with v4.36.0: {count} files, SHA256 {digest}")
    require((count, digest) == (8716, MATHLIB_TREE), "Mathlib source mismatch")


def sources():
    files = sorted(p for p in ROOT.rglob("*.lean")
                   if not {".lake", ".git"}.intersection(p.relative_to(ROOT).parts))
    expected = {ROOT / f"BaileyStevens/{m}.lean" for m in MODULES}
    expected.update({ROOT / "Challenge.lean", ROOT / "Solution.lean", ROOT / "Audit.lean", ROOT / "BaileyStevens.lean"})
    require(set(files) == expected, "Lean source inventory changed")
    banned = re.compile(r"\b(?:sorry|admit|native_decide|unsafe|axiom|sorryAx|implemented_by)\b")
    names = set()
    for path in files:
        src = text(path)
        scanned = re.sub(r"^  sorry$", "", src, flags=re.M) if path == ROOT / "Challenge.lean" else src
        require(not banned.search(scanned), "forbidden declaration or token in " + path.name)
        if path.parent == ROOT / "BaileyStevens":
            names.update(re.findall(r"^theorem\s+(\w+)", src, re.M))
        print(f"SHA256 {sha(src)}  {path.relative_to(ROOT)}")
    print(f"Forbidden tokens across {len(files)} Lean files: 0")
    src = text("BaileyStevens/Definitions.lean")
    segment = src[src.index("namespace Tight"):src.index("end Tight")].rstrip() + "\n"
    require(sha(segment) == DEFINITIONS, "upstream definition text mismatch")
    print("Upstream d3dbc6f0a6e87ee69238d653b045db30ca5a6c63, definition SHA256", DEFINITIONS)
    data = text("data/seeds.json")
    require(sha(data) == SEEDS, "supplied data changed")
    records = json.loads(data)
    lean = text("BaileyStevens/Seeds.lean")
    instances = text("BaileyStevens/Instances.lean")
    for r in records:
        n, k, p, u, orders = (r[key] for key in ("n", "k", "p", "units", "orders"))
        key = f"{n}_{k}"
        body = ",\n".join("  " + str(row) for row in orders)
        decl = f"def seed_{key} : Seed := ⟨{p}, {u}, [\n{body}]⟩"
        require(lean.count(decl) == 1, "Lean seed mismatch " + key)
        m = p * len(u) * len(orders)
        blocks = {(10, 3): 5, (11, 3): 2, (11, 4): 2}.get((n, k), 1)
        goal = (f"theorem decomposition_{key} :\n    IsTightHamiltonDecomposition {k} "
                f"(cycles {n} {m} (seed_{key}.table {blocks}))")
        require(goal in instances, "wrong action or number of cycles " + key)
        require("exists_" + key in names, "missing existence theorem " + key)
    print("Supplied seeds and Lean declarations agree. SHA256", SEEDS)
    yes = no = 0
    for n in range(5, 13):
        for k in range(2, n - 1):
            pos = math.comb(n, k) % n == 0
            label = "exists" if pos else "impossible"
            require(f"{label}_{n}_{k}" in names, f"missing decision {n},{k}")
            yes += int(pos)
            no += int(not pos)
    require((yes, no) == (27, 17), "classification counts")
    print(f"Bounded classification: {yes} existence, {no} nonexistence, {yes + no} total.")
    directives = re.findall(r"^#print axioms (\S+)$", text("Audit.lean"), re.M)
    require(set(directives) == {NS + n for n in names} and len(directives) == len(names),
            "incomplete or duplicate directives in Audit.lean")
    return directives


def dependencies(expected):
    out = run("lake", "env", "lean", "Audit.lean")
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)
    reports.extend((name, "") for name in
                   re.findall(r"'([^']+)' does not depend on any axioms", out))
    require(sorted(name for name, _ in reports) == sorted(expected), "incomplete reports")
    full = 0
    for name, raw in reports:
        deps = {s.strip() for s in raw.split(",") if s.strip()}
        require(deps <= ALLOW, f"nonstandard dependency for {name}: {deps - ALLOW}")
        full += int(deps == ALLOW)
        if name.removeprefix(NS).startswith(("exists_", "impossible_", "decomposition_",
                                             "bailey_", "coverage_", "single_block_fails_")):
            require(deps == ALLOW, "unexpected dependency set for " + name)
    print(f"PASS {len(reports)} public theorems: {full} use the standard three,"
          f" {len(reports)-full} use a subset. No extra dependencies.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="Replay all imports from the empty environment in a single run.")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    checks = sources()
    run("python3", "scripts/verify_seeds.py")
    versions()
    dependencies(checks)
    if args.fresh:
        log = run("lake", "env", "leanchecker", "-v", "--fresh", "BaileyStevens")
        require("replaying BaileyStevens with --fresh" in log, "missing full replay")
    else:
        # Each proof-bearing module runs in its own process, with its declared imports.
        for m in MODULES:
            target = "BaileyStevens." + m
            log = run("lake", "env", "leanchecker", "-v", target)
            require("replaying " + target in log, "missing replay for " + target)
        wrapper = text("BaileyStevens.lean").strip()
        require(wrapper == "module\n\npublic import BaileyStevens.Classification\n"
                "public import BaileyStevens.Collisions", "unexpected root declarations")
    print("PASS build, finite certificates, public theorem dependencies and kernel replay.")


if __name__ == "__main__":
    main()
