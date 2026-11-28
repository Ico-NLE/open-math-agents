"""Verify a bounded-witness certificate for arbitrary-dimensional weighted Bernoulli sums.

Run python3 weighted_bernoulli_prefix_certificate.py [certificate.json.gz].
The proof and the meaning of the prefix and tail columns are given in
weighted_bernoulli_prefix.md. All comparisons use integer arithmetic.
"""

import argparse
import gzip
import json
from fractions import Fraction
from pathlib import Path

from weighted_bernoulli_certificate import Cube


def check_leaf(cube, rank, entry, wins, losses):
    # A probability-only leaf needs no information about the losing sets.
    bias = Fraction(1, 4)
    if entry:
        if len(entry) < 3 or len(entry) % 2 != 1:
            raise ValueError("invalid dual certificate")
        denominator, *terms = entry
        if type(denominator) is not int or denominator <= 0:
            raise ValueError("invalid common denominator")
        prefix_cover = [0] * cube.dimension
        total = tail_cover = 0
        for mask, coefficient in zip(terms[::2], terms[1::2]):
            if type(mask) is not int or not 0 <= mask < cube.size or mask.bit_count() > rank:
                raise ValueError("invalid dual subset")
            if type(coefficient) is not int or coefficient == 0:
                raise ValueError("invalid dual coefficient")
            total += coefficient
            if coefficient < 0:
                if not (wins >> mask) & 1:
                    raise ValueError("negative coefficient uses an unproved winner")
            elif mask not in losses:
                raise ValueError("positive coefficient uses an unproved loss")
            elif mask.bit_count() == rank:
                tail_cover += coefficient
                # Turn on every bit after the final selected position.
                mask |= cube.size - (1 << mask.bit_length())
            for j in range(1, cube.dimension + 1):
                prefix_cover[j-1] += coefficient * (mask % (1 << j)).bit_count()
        if tail_cover < denominator:
            raise ValueError("dual does not cover the tail")
        if any(c < j * denominator for j, c in enumerate(prefix_cover, 1)):
            raise ValueError("dual does not cover every prefix")
        if total <= 3 * denominator:
            return
        bias = max(bias, Fraction(denominator, total))
    u, v = bias.as_integer_ratio()
    mass = sum((wins & level).bit_count() * u**i * (v-u)**(cube.dimension-i)
               for i, level in enumerate(cube.levels))
    if mass < u * v**(cube.dimension-1):
        raise ValueError("prefix wins have insufficient probability")


def verify(path):
    with gzip.open(path, "rt") as source:
        cert = json.load(source)
    n, rank = cert["n"], cert["k"]
    if type(n) is not int or type(rank) is not int or not 1 <= rank <= n <= 22:
        raise ValueError("unsupported prefix or witness size")
    cube = Cube(n)
    # If the heaviest coordinate wins alone, the desired bound is immediate.
    pending = [(0, frozenset({1}))]
    splits = leaves = 0
    for entry in cert["tree"]:
        if not pending:
            raise ValueError("extra entry after a complete tree")
        wins, losses = pending.pop()
        if type(entry) is int:
            if not 0 <= entry < cube.size or entry.bit_count() > rank:
                raise ValueError("invalid branch subset")
            pending.append((wins, losses | {entry}))
            pending.append((wins | cube.above(entry), losses))
            splits += 1
        elif type(entry) is list:
            check_leaf(cube, rank, entry, wins, losses)
            leaves += 1
        else:
            raise ValueError("invalid tree entry")
    if pending:
        raise ValueError("unfinished tree")
    return n, rank, splits, leaves


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("certificate", type=Path, nargs="?",
                        default=Path(__file__).with_name("weighted_bernoulli_prefix.json.gz"))
    n, rank, splits, leaves = verify(parser.parse_args().certificate)
    print(f"Verified in every dimension for 1/4 <= p <= 1/3 and witness size <= {rank}. "
          f"Prefix {n}, {splits} splits, {leaves} leaves.")
