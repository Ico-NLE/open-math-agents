"""Verify the finite part for two arbitrary weights and n ordinary unit weights.

The sum of the two exceptional weights is at most six. Every comparison is
exact. The proof for all other weights and dimensions is in the companion note.
"""

from fractions import Fraction
from functools import lru_cache
from math import ceil, comb


@lru_cache(maxsize=4096)
def lower_bounds(k, i, j, ell):
    # Each line A+B*s is strictly below the quota, where s is the combined
    # weight of the exceptional coordinates. Remove the last line if those
    # two coordinates already win together.
    lines = [(Fraction(k-1), Fraction(0)), (Fraction(i+j-2, 2), Fraction(1, 2))]
    if ell > 0:
        lines.append((Fraction(ell-1), Fraction(1)))
    candidates = {Fraction(0), Fraction(6)}
    for a, b in lines:
        for c, d in lines:
            if b != d:
                s = (a-c)/(d-b)
                if 0 < s < 6:
                    candidates.add(s)
    return [(s, max(a+b*s for a, b in lines)) for s in candidates]


def verify():
    checked = 0
    for n in range(1, 145):
        coefficients = [comb(n, h) for h in range(n+1)]

        @lru_cache(maxsize=None)
        def tails(p):
            u, v = p.as_integer_ratio()
            result = [0] * (n+2)
            for h in range(n, -1, -1):
                result[h] = result[h+1] + coefficients[h]*u**h*(v-u)**(n-h)
            return result

        # i and j are the numbers of ordinary successes required after
        # selecting only the larger or only the smaller exceptional weight.
        smallest_k = max(2, ceil(Fraction(n, 4)))
        largest_k = min(n+1, ceil(Fraction(n+6, 3)))
        for k in range(smallest_k, largest_k+1):
            for i in range(max(1, k-6), k+1):
                for j in range(i, k+1):
                    for ell in range(max(0, k-6), i+1):
                        if k <= n and ell and abs(k+ell-i-j) > 1:
                            continue
                        if k <= n and not ell and i+j > k+1:
                            continue
                        floor = min(t/(n+s) for s, t in lower_bounds(k, i, j, ell))
                        if floor >= Fraction(1, 3):
                            continue
                        p = max(Fraction(1, 4), floor)
                        u, v = p.as_integer_ratio()
                        q = v-u
                        d = tails(p)
                        mass = q*q*d[k] + u*q*(d[i]+d[j]) + u*u*d[ell]
                        if mass < u*v**(n+1):
                            raise ValueError(f"n={n}, thresholds={(k,i,j,ell)}, bias={p}")
                        checked += 1
    return checked


if __name__ == "__main__":
    print(f"Verified {verify()} threshold patterns for one through 144 ordinary coordinates.")
