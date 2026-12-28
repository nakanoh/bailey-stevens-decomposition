"""Check the complete tracked distribution before fetching any dependencies."""

import os
from pathlib import Path
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
expected = set("""
.github/workflows/ci.yml .gitignore LICENSE README.md README.ja.md SHA256SUMS
audit_log.txt comparator.json formalization.yaml lake-manifest.json lakefile.toml lean-toolchain
Audit.lean BaileyStevens.lean Challenge.lean Solution.lean
BaileyStevens/Checker.lean BaileyStevens/Classification.lean BaileyStevens/Collisions.lean
BaileyStevens/Complement.lean BaileyStevens/Counting.lean BaileyStevens/Definitions.lean
BaileyStevens/Instances.lean BaileyStevens/Seeds.lean
data/coverage_13_4.csv data/cycles_13_4.csv data/seeds.json
scripts/audit.py scripts/check_tree.py scripts/edge_index.py scripts/verify_seeds.py
""".split())
tracked = set(subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")[:-1])
if tracked != expected:
    raise SystemExit(f"Unexpected or missing tracked paths: {sorted(tracked ^ expected)}")
for name in tracked:
    path = Path(name)
    if path.is_symlink() or not path.is_file():
        raise SystemExit(f"Expected a regular file: {name}")
entries = Path("SHA256SUMS").read_text().splitlines()
if [line[66:] for line in entries] != sorted(tracked - {"SHA256SUMS"}):
    raise SystemExit("SHA256SUMS must cover every other tracked file exactly once in path order")
print(f"PASS {len(tracked)} expected regular files, no temporary files or caches tracked.")
