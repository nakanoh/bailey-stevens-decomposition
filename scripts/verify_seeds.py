#!/usr/bin/env python3
"""Independent enumeration using sorted tuples of vertices for hyperedges."""

import json
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path

SEEDS = Path(__file__).resolve().parents[1] / "data" / "seeds.json"
CASES = (
    (7, 3), (8, 3), (9, 4), (10, 3), (10, 4), (11, 3),
    (11, 4), (11, 5), (12, 5), (12, 6), (13, 3), (13, 4),
)
# Number of distinct edges with the stated single-block action, in failing cases.
SINGLE_BLOCK = {(10, 3): 78, (11, 3): 99, (11, 4): 253}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def edge_counts(n, k, p, units, orders, blocks):
    """Act on 'blocks' consecutive blocks of length p, fixing the other vertices."""
    vertices = list(range(n))
    frequencies = Counter()
    for u, s, order in product(units, range(p), orders):
        cycle = []
        for x in order:
            block, residue = divmod(x, p)
            y = block * p + (u * residue + s) % p if block < blocks else x
            cycle.append(y)
        check(sorted(cycle) == vertices, f"Not a permutation: {cycle}")
        extended = cycle + cycle[:k-1]
        for start in range(n):
            edge = tuple(sorted(extended[start:start+k]))
            frequencies[edge] += 1
    return frequencies


def main():
    records = json.loads(SEEDS.read_text(encoding="utf-8"))
    check(tuple((r["n"], r["k"]) for r in records) == CASES, "Unexpected case list")
    print(" n  k   orders  cycles   single-block distinct   all-full-blocks distinct   excess   missing")
    total_cycles = total_edges = 0
    for r in records:
        n, k, p, units, orders = (r[key] for key in ("n", "k", "p", "units", "orders"))
        case = (n, k)
        check(1 <= p <= n and all(gcd(u, p) == 1 for u in units), f"Invalid action: {case}")
        check(all(sorted(o) == list(range(n)) for o in orders), f"Invalid order: {case}")
        target = Counter(combinations(range(n), k))
        single = edge_counts(**r, blocks=1)
        full = edge_counts(**r, blocks=n // p)
        cycles = p * len(units) * len(orders)
        check(len(single) == SINGLE_BLOCK.get(case, len(target)), f"Single-block mismatch: {case}")
        if case not in SINGLE_BLOCK:
            check(single == full, f"Unexpected action difference: {case}")
        excess = sum((full - target).values())
        missing = sum((target - full).values())
        print(f"{n:2d} {k:2d}   {len(orders):6d}  {cycles:6d}   {len(single):13d}/{len(target):3d}"
              f"   {len(full):19d}/{len(target):3d}   {excess:6d}   {missing:7d}")
        check(full == target, f"Coverage mismatch: {case}")
        total_cycles += cycles
        total_edges += len(target)
    print(f"PASS (all full blocks): {len(records)} cases, {total_cycles} cycles, {total_edges} edges.")
    print("The single-block action has incomplete coverage for (10,3), (11,3), (11,4).")


if __name__ == "__main__":
    main()
