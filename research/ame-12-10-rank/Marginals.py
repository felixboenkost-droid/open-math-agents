"""Exact arithmetic for the five-level marginal rank bounds in Marginals.md."""
from fractions import Fraction
from math import ceil, comb, prod

rows = [
    (7, (7,), Fraction(1, 4), 3125),
    (8, (6, 7), Fraction(1, 28), 1094),
    (9, (6, 7, 9), Fraction(1, 112), 219),
    (10, (6, 7, 8, 9), Fraction(11, 5376), 48),
    (11, (6, 7, 8, 9, 11), Fraction(11, 21504), 10),
]

for m, roots, expected, rounded in rows:
    values = [prod(root - w for root in roots) for w in range(m + 1)]
    if not (len(roots) <= m - 6 and min(values) >= 0 and values[0] > 0):
        raise ValueError(f"Bad polynomial at {m}")
    total = sum(comb(m, i) * 3**i * v for i, v in enumerate(values))
    mass = Fraction(total, 4**m * values[0])
    rank = Fraction(10**(12 - m), 2**m) / mass
    if mass != expected or ceil(rank) != rounded:
        raise ArithmeticError(f"Certificate mismatch at {m}")
    print(f"{m} sites: identity mass <= {mass}, rank >= {rank} (integer >= {rounded})")
