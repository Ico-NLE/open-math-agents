"""Check a full-dimensional certificate for the weighted Bernoulli conjecture.

Usage: python3 weighted_bernoulli_certificate.py [certificate.json.gz]

Fix 0 < p <= 1/3, sort weights in decreasing order, and scale them by 1/p.
The scaled weights x have sum 1/p and the winning quota is one. A selection
is encoded by a bit mask, with bit zero the heaviest weight. If the heaviest
weight is at least one it wins on its own with probability p.

At each branch the encoded selection either wins (first child) or has total
weight strictly less than one (second child). Every selection that dominates
a proved winner at every prefix of the sorted coordinates also wins, by
summation by parts. Their union is a fixed increasing event W.

At a leaf, nonnegative multipliers lambda_S are given for losses on the
branch. For every prefix of length j we check sum_S lambda_S * |S ∩ [j]| >= j.
Multiplying by x_j - x_(j+1) and summing shows 1/p = sum x <= sum_S lambda_S
* x(S) < H = sum lambda_S. If H <= 3 the branch is impossible. Otherwise set
u = 1/H. If Pr_u(W) >= u, then Pr_p(W) >= p by the theorem 'propagate' in
WeightedBernoulli.lean. The checker recomputes Pr_u(W) exactly by
cardinality. Padding with zeros covers every smaller positive dimension.
"""

import argparse
import gzip
import json
from functools import lru_cache
from math import gcd
from pathlib import Path


class Cube:
    def __init__(self, dimension):
        self.dimension = dimension
        self.size = 1 << dimension
        width = (self.size + 7) // 8
        levels = [bytearray(width) for _ in range(dimension + 1)]
        # For prefix j, row h encodes selections having exactly h of its bits.
        prefix_rows = [[bytearray(width) for _ in range(j + 1)]
                       for j in range(dimension + 1)]
        for mask in range(self.size):
            i, bit = divmod(mask, 8)
            flag = 1 << bit
            levels[mask.bit_count()][i] |= flag
            count = 0
            for j in range(1, dimension + 1):
                count += (mask >> (j - 1)) & 1
                prefix_rows[j][count][i] |= flag
        self.levels = [int.from_bytes(row, "little") for row in levels]
        self.prefix = []
        for rows in prefix_rows:
            at_least = [int.from_bytes(row, "little") for row in rows]
            for i in range(len(rows) - 2, -1, -1):
                at_least[i] |= at_least[i + 1]
            self.prefix.append(at_least)

    @lru_cache(maxsize=4096)
    def above(self, mask):
        result = (1 << self.size) - 1
        count = 0
        for j in range(1, self.dimension + 1):
            if mask & (1 << (j - 1)):
                count += 1
                result &= self.prefix[j][count]
        return result

    def check_leaf(self, entry, wins, losses):
        if len(entry) < 3 or len(entry) % 2 != 1:
            raise ValueError("invalid leaf")
        denom, *terms = entry
        if type(denom) is not int or denom <= 0:
            raise ValueError("nonpositive denominator")
        cover = [0] * self.dimension
        total = 0
        for mask, numerator in zip(terms[::2], terms[1::2]):
            if type(mask) is not int or mask not in losses:
                raise ValueError("weight assigned to a selection not proved losing")
            if type(numerator) is not int or numerator <= 0:
                raise ValueError("nonpositive covering coefficient")
            total += numerator
            for j in range(1, self.dimension + 1):
                cover[j - 1] += numerator * (mask & ((1 << j) - 1)).bit_count()
        if any(n < j * denom for j, n in enumerate(cover, 1)):
            raise ValueError("incomplete prefix cover")
        if total <= 3 * denom:
            return
        factor = gcd(denom, total)
        u, v = denom // factor, total // factor
        mass = sum((wins & level).bit_count() * u**k * (v-u)**(self.dimension-k)
                   for k, level in enumerate(self.levels))
        if mass < u * v**(self.dimension - 1):
            raise ValueError("insufficient probability at the certified bias")


def verify(path):
    with gzip.open(path, "rt") as source:
        cert = json.load(source)
    m = cert["dimension"]
    if type(m) is not int or not 1 <= m <= 20:
        raise ValueError("unsupported dimension")
    cube = Cube(m)
    # Preorder encoding. Each split must discharge both children.
    pending = [(0, frozenset({1}))]
    splits = leaves = 0
    for index, entry in enumerate(cert["tree"]):
        if not pending:
            raise ValueError(f"unexpected entry {index}")
        wins, losses = pending.pop()
        if type(entry) is int:
            if not 0 <= entry < cube.size:
                raise ValueError("invalid subset")
            pending.append((wins, losses | {entry}))
            pending.append((wins | cube.above(entry), losses))
            splits += 1
        elif isinstance(entry, list):
            cube.check_leaf(entry, wins, losses)
            leaves += 1
        else:
            raise ValueError("invalid certificate entry")
    if pending:
        raise ValueError("unfinished proof tree")
    return m, splits, leaves


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("certificate", type=Path, nargs="?",
                        default=Path(__file__).with_name("weighted_bernoulli_certificate.json.gz"))
    m, splits, leaves = verify(parser.parse_args().certificate)
    print(f"Verified for all real weights in dimensions 1 through {m} and all p in [0,1/3]. "
          f"Checked {splits} splits and {leaves} leaves.")
