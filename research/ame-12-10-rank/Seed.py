"""Independent integer checks for a six-uniform twelve-qubit mixed state.

Only the Python standard library is needed. Each pair is an X and Z bitmask
with the first site in the least significant bit. The Hermitian representative
uses Y on a site where both bits are set.
"""
from collections import Counter
from itertools import combinations

GENERATORS = (
    (3851, 3836), (3159, 3383), (1268, 3911), (3647, 2269),
    (3167, 1712), (241, 39), (643, 2323), (1401, 1907),
)


def symplectic(v, w):
    x, z = v
    y, t = w
    return ((x & t).bit_count() + (y & z).bit_count()) % 2


def check_seed():
    if any(symplectic(v, w) for v in GENERATORS for w in GENERATORS):
        raise ArithmeticError("noncommuting generators")
    words = {(0, 0)}
    for x, z in GENERATORS:
        words |= {(a ^ x, b ^ z) for a, b in words}
    counts = Counter((x | z).bit_count() for x, z in words)
    expected = {0: 1, 7: 36, 8: 69, 9: 56, 10: 48, 11: 36, 12: 10}
    if len(words) != 256 or counts != expected:
        raise ArithmeticError(counts)
    print("Stabilizer weight distribution", dict(sorted(counts.items())))
    print("Joint +1 space dimension", 2**12 // len(words))
    return words


def logical_supports():
    """For each six-set enumerate commuting Pauli strings by solving over F2.

    Logical classes are labeled by a deterministic reduction modulo the eight
    stabilizer generators. Return the sets of six-cuts on which they appear.
    """
    check_seed()
    basis = {}
    for x, z in GENERATORS:
        v = (z << 12) | x
        for i in sorted(basis, reverse=True):
            if v >> i & 1:
                v ^= basis[i]
        basis[v.bit_length()-1] = v

    def quotient(word):
        for i in sorted(basis, reverse=True):
            if word >> i & 1:
                word ^= basis[i]
        return word

    classes = {}
    for number, cut in enumerate(combinations(range(12), 6)):
        pivots = {}
        ker = [0]
        for j in (*cut, *(k+12 for k in cut)):
            v = 1 << j
            s = sum(symplectic((v & 4095, v >> 12), g) << i
                    for i, g in enumerate(GENERATORS))
            while s:
                k = s.bit_length()-1
                if k not in pivots:
                    pivots[k] = (s, v)
                    break
                t, w = pivots[k]
                s ^= t
                v ^= w
            else:
                ker += [u ^ v for u in ker]
        visible = {quotient(v) for v in ker}
        if len(visible) != 16:
            raise ArithmeticError(cut)
        for label in visible:
            classes.setdefault(label, []).append(number)
    if len(classes) != 256 or len(classes[0]) != 924:
        raise ArithmeticError("incomplete logical coverage")
    print("All 256 logical labels seen, minimum sides per label",
          min(map(len, classes.values())))
    return classes


if __name__ == "__main__":
    logical_supports()
