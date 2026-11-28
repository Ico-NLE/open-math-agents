"""Exact interval proof for three near-equal exceptional weights and 14..99 unit weights.

All other parts of the theorem are in weighted_bernoulli_three_exceptions.md.
A box stores ranges for p, c, x, and y. The exceptional weights are c+x, c+y, c
with 0 <= y <= x and x+y <= 6. The upper cut is evaluated at box endpoints.
"""

from fractions import Fraction
from functools import lru_cache
from math import ceil, comb


def verify_dimension(n):
    coefficients = [comb(n, i) for i in range(n+1)]

    @lru_cache(maxsize=None)
    def tails(bias):
        u, v = bias.as_integer_ratio()
        result = [0] * (n+2)
        for i in range(n, -1, -1):
            result[i] = result[i+1] + coefficients[i]*u**i*(v-u)**(n-i)
        return result

    zero = Fraction(0)
    initial = ((Fraction(1, 4), Fraction(1, 3)), (zero, Fraction(n)),
               (zero, Fraction(6)), (zero, Fraction(3)))
    pending = [(initial, 0)]
    boxes = max_depth = 0
    while pending:
        box, depth = pending.pop()
        boxes += 1
        max_depth = max(max_depth, depth)
        (p, p_max), (c, c_max), (x, x_max), (y, y_max) = box
        if x+y > 6 or y > x_max:
            continue
        x_max = min(x_max, 6-y)
        y_max = min(y_max, 6-x, x_max)
        x = max(x, y)
        if x > x_max or y > y_max:
            continue
        box = ((p, p_max), (c, c_max), (x, x_max), (y, y_max))
        u, v = p.as_integer_ratio()
        counts = tails(p)
        mass = 0
        for mask in range(8):
            h = mask.bit_count()
            slopes = (3*p_max-h, p_max-(mask & 1), p_max-((mask >> 1) & 1))
            cut = n*p_max + sum(max(s*lo, s*hi) for s, (lo, hi) in zip(slopes, box[1:]))
            need = max(0, min(n+1, ceil(cut)))
            mass += u**h * (v-u)**(3-h) * counts[need]
        if mass >= u*v**(n+2):
            continue
        if depth >= 32:
            raise ValueError(f"unverified box in dimension {n+3}: {box}")
        # These sizes only choose which interval to split. Both halves are checked.
        widths = ((p_max-p)*(n+3*c_max+x_max+y_max), (c_max-c)*Fraction(3, 4),
                  (x_max-x)/2, (y_max-y)/2)
        i = max(range(4), key=widths.__getitem__)
        lo, hi = box[i]
        midpoint = (lo+hi)/2
        for half in ((lo, midpoint), (midpoint, hi)):
            pending.append((box[:i]+(half,)+box[i+1:], depth+1))
    return boxes, max_depth


if __name__ == "__main__":
    results = [verify_dimension(n) for n in range(14, 100)]
    print(f"Verified {sum(b for b, _ in results)} boxes for 14 through 99 ordinary coordinates. "
          f"Maximum depth {max(d for _, d in results)}.")
