"""Generate the Fourier-row sets for the two fixed subspaces, over F_5.

Run with Python 3.10+ and redirect stdout to the C++ checker.
"""
import contextlib
import sys
from itertools import combinations
from Seed import logical_supports

# Zero-diagonal graph from KitaKen1/ame-11-10-lean, lean/QuinaryGraph.lean.
# Original source and MIT license below.
GRAPH = (
    (0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 3),
    (0, 0, 0, 3, 2, 4, 2, 1, 4, 4, 4, 0),
    (0, 0, 0, 2, 1, 0, 0, 4, 1, 1, 0, 2),
    (0, 3, 2, 0, 2, 2, 3, 2, 4, 4, 3, 2),
    (0, 2, 1, 2, 0, 0, 3, 4, 1, 3, 3, 3),
    (0, 4, 0, 2, 0, 0, 3, 4, 4, 4, 3, 1),
    (4, 2, 0, 3, 3, 3, 0, 3, 0, 2, 3, 1),
    (4, 1, 4, 2, 4, 4, 3, 0, 1, 4, 0, 4),
    (4, 4, 1, 4, 1, 4, 0, 1, 0, 4, 4, 4),
    (4, 4, 1, 4, 3, 4, 2, 4, 4, 0, 3, 1),
    (4, 4, 0, 3, 3, 3, 3, 0, 4, 3, 0, 2),
    (3, 0, 2, 2, 3, 1, 1, 4, 4, 1, 2, 0),
)
L = (
    (3, 0, 3, 1, 2, 2, 4, 1, 2, 4, 3, 2),
    (4, 4, 4, 4, 0, 0, 1, 2, 0, 4, 3, 2),
)
DIRECTIONS = [(1, i) for i in range(5)] + [(0, 1)]


def solve(a, b):
    """Solve a square system with two right hand sides by elimination."""
    aug = [row + rhs for row, rhs in zip(a, b)]
    for j in range(len(a)):
        k = next(i for i in range(j, len(a)) if aug[i][j])
        aug[j], aug[k] = aug[k], aug[j]
        inv = pow(aug[j][j], -1, 5)
        aug[j] = [inv*x % 5 for x in aug[j]]
        for i in range(len(a)):
            if i != j:
                f = aug[i][j]
                aug[i] = [(x-f*y) % 5 for x, y in zip(aug[i], aug[j])]
    x = [row[-2:] for row in aug]
    for i, row in enumerate(a):
        if [sum(row[j]*x[j][k] for j in range(len(a))) % 5 for k in range(2)] != b[i]:
            raise ArithmeticError("incorrect inverse")
    return x


def frequencies(s):
    t = sorted(set(range(12)) - set(s))
    a = [[GRAPH[i][j] for j in s] for i in t]
    b = [[col[i] for col in L] for i in t]
    u = solve(a, b)
    k = [[sum(col[j]*u[i][v] for i, j in enumerate(s)) % 5 for v in range(2)]
         for col in L]
    for v, w in DIRECTIONS:
        i, j = [(x*v+y*w) % 5 for x, y in k]
        yield 5*i+j


def main():
    if any(GRAPH[i][j] != GRAPH[j][i] for i in range(12) for j in range(12)):
        raise ArithmeticError("graph must be symmetric")
    if len({tuple((u*x + v*y) % 5 for x, y in zip(*L))
            for u in range(5) for v in range(5)}) != 25:
        raise ArithmeticError("labels are not distinct")
    cuts = [tuple(frequencies(s)) for s in combinations(range(12), 6)]
    with contextlib.redirect_stdout(sys.stderr):
        visible = logical_supports()
    for p in sorted(visible):
        masks = [0]*len(DIRECTIONS)
        for side in visible[p]:
            for i, k in enumerate(cuts[side]):
                masks[i] |= 1 << k
        if p == 0 and min(masks) != (1 << 25)-1:
            raise ArithmeticError("incomplete coverage for identity")
        print(*masks)


if __name__ == "__main__":
    main()

# Graph data from sjbevins/AME-paper-materials at 2713599bec8fb429f6bb796b1ee4628dd4b51ef4.
# MIT License
#
# Copyright (c) 2026 Samuel Bevins and Yunus Bidav
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.
