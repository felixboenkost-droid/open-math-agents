"""Generate exact input for the F25-line exclusion using integer operations.
Uses Plane.py for its graph and Seed.py for the binary generators.
"""
from itertools import combinations
from contextlib import redirect_stdout
import sys
from Plane import GRAPH
from Seed import logical_supports, symplectic

A = (3, 3, 2, 1, 3, 2, 2, 0, 3, 2, 4, 0)
B = (1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2)


def root(x):
    """The action of the square root of two on the twelve-dimensional space."""
    return [(-A[i]*x[i] - sum(GRAPH[i][j]*B[j]*x[j] for j in range(12))) % 5
            for i in range(12)]


def columns():
    cols = []
    for i in range(12):
        e = [int(i == j) for j in range(12)]
        if root(root(e)) != [2*a for a in e]:
            raise ArithmeticError("wrong field action")
        if i < 6:
            cols.extend((e, root(e)))
    return cols


def solve(matrix, rhs):
    a = [r+s for r, s in zip(matrix, rhs)]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j] % 5)
        a[j], a[i] = a[i], a[j]
        b = pow(a[j][j], -1, 5)
        a[j] = [b*z % 5 for z in a[j]]
        for k in range(len(a)):
            if k != j:
                c = a[k][j]
                a[k] = [(x-c*y) % 5 for x, y in zip(a[k], a[j])]
    x = [r[len(a):] for r in a]
    for i, row in enumerate(matrix):
        check = [sum(u*v for u,v in zip(row,col)) % 5 for col in zip(*x)]
        if check != rhs[i]:
            raise ArithmeticError("substitution failed")
    return x


def forms(s, cols):
    t = sorted(set(range(12)) - set(s))
    all_cols = cols + [root(c) for c in cols]
    a = [[GRAPH[i][j] for j in s] for i in t]
    b = [[col[i] for col in all_cols] for i in t]
    u = solve(a, b)
    pairing = [[sum(col[j]*v for j, v in zip(s, sol)) % 5 for sol in zip(*u)]
               for col in all_cols]
    out = []
    for row in (0, 12):
        for col in (0, 12):
            def entry(i, j):
                if i < j:
                    return 0
                x = pairing[row+i][col+j]
                return (x + (pairing[row+j][col+i] if i != j else 0)) % 5
            out.append([entry(i,j) for i in range(12) for j in range(12)])
    return out


def main():
    cols = columns()
    solve(list(map(list,zip(*cols))), [[int(i==j) for j in range(12)] for i in range(12)])
    sides = list(combinations(range(12),6))
    if any(set(s)&set(t) for s,t in zip(sides,reversed(sides))):
        raise ArithmeticError("ordering")
    baseline = None
    linear = []
    for side in sides[:462]:
        a,b,c,d = forms(side, cols)
        invariant = [((u+v)%5, (w+2*z)%5) for u,v,w,z in zip(b,c,d,a)]
        if baseline is not None and invariant != baseline:
            raise ArithmeticError("grouping by two numbers is invalid")
        baseline = invariant
        linear.append(a+[(u-v)%5 for u,v in zip(b,c)])
    with redirect_stdout(sys.stderr):
        visible = logical_supports()
    labels = sorted(visible)
    if labels[0]!=0:
        raise ArithmeticError("identity not first")
    masks = [0]*924
    for j, label in enumerate(labels):
        for i in visible[label]:
            masks[i] |= 1<<j
    if any(m.bit_count()!=16 for m in masks):
        raise ArithmeticError("bad cut size")
    # Serialize both forms, then the masks and the commutation table.
    out = sys.stdout.buffer
    for i in range(144):
        for j in (i,i+144):
            out.write(bytes(row[j] for row in linear))
    for mask in masks:
        out.write(mask.to_bytes(32, 'little'))
    paulis = [(x & 4095, x >> 12) for x in labels]
    out.write(bytes(symplectic(x,y) for x in paulis for y in paulis))


if __name__ == "__main__":
    main()
