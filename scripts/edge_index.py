#!/usr/bin/env python3
"""Recreate or verify the 55 orders and inverse edge index for (13, 4)."""

import argparse
import csv
import io
import json
from itertools import combinations, product
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def render(rows):
    out = io.StringIO(newline="")
    csv.writer(out, lineterminator="\n").writerows(rows)
    return out.getvalue()


def tables():
    seed, = [r for r in json.loads((DATA / "seeds.json").read_text(encoding="utf-8"))
             if (r["n"], r["k"]) == (13, 4)]
    base, = seed["orders"]
    cycles = [["cycle", "u", "s", *[f"v{i}" for i in range(13)]]]
    by_edge = {}
    for j, (u, s) in enumerate(product(seed["units"], range(11))):
        order = [(u * x + s) % 11 if x < 11 else x for x in base]
        if sorted(order) != list(range(13)):
            raise ValueError(f"Invalid cycle {j}")
        cycles.append([j, u, s, *order])
        for i in range(13):
            edge = tuple(sorted(order[(i + a) % 13] for a in range(4)))
            if edge in by_edge:
                raise ValueError(f"Duplicate {edge}")
            by_edge[edge] = (j, i, u, s)
    if sorted(by_edge) != list(combinations(range(13), 4)) or len(cycles) != 56:
        raise ValueError("Incomplete coverage")
    index = [["a", "b", "c", "d", "cycle", "start", "u", "s"]]
    index.extend([*e, *by_edge[e]] for e in sorted(by_edge))
    return {"cycles_13_4.csv": render(cycles), "coverage_13_4.csv": render(index)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate both CSV files")
    args = parser.parse_args()
    for name, expected in tables().items():
        path = DATA / name
        if args.write:
            path.write_bytes(expected.encode())
        if path.read_text(encoding="utf-8") != expected:
            raise ValueError(f"{name} does not match the supplied seed")
    print("PASS (13,4) lookup tables: 55 cycles and 715 distinct edges with inverse indices.")


if __name__ == "__main__":
    main()
