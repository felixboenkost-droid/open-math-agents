"""Verify the finite part of the seven-site obstruction using only Python."""
from itertools import combinations
from collections import Counter
from Seed import GENERATORS, check_seed, symplectic


def full_labels(sites):
    """Enumerate all 3^7 full-support words commuting with the seed."""
    choices = [(0, 0)]
    for site in sites:
        choices = [(x | (u << site), z | (v << site))
                   for x, z in choices for u, v in ((1, 0), (0, 1), (1, 1))]
    return {x | (z << 12) for x, z in choices
            if all(symplectic((x, z), g) == 0 for g in GENERATORS)}


def triples(labels):
    return [frozenset((a, b, a ^ b))
            for a in labels for b in labels if a < b < a ^ b and a ^ b in labels]


def removable(edges):
    """Check that the argument on unit eigenspaces can peel every component."""
    while edges:
        degrees = Counter(x for edge in edges for x in edge)
        for edge in edges:
            for x in edge:
                incident = [e for e in edges if x in e]
                if not all(degrees[y] == 1 for y in edge if y != x):
                    continue
                if all(any(degrees[y] == 1 for y in e if y != x) for e in incident):
                    break
            else:
                continue
            edges = [e for e in edges if e != edge]
            break
        else:
            return False
    return True


def main():
    check_seed()
    hist = Counter()
    for sites in combinations(range(12), 7):
        edges = triples(full_labels(sites))
        if not removable(edges):
            raise ArithmeticError(sites)
        hist[len(edges), len(set().union(*edges))] += 1
    print("Triples, participating labels, seven-sets")
    for (edges, labels), count in sorted(hist.items()):
        print(edges, labels, count)
    if sum(hist.values()) != 792:
        raise ArithmeticError("wrong number of seven-sets")
    print("All 792 systems admit the elimination.")


if __name__ == "__main__":
    main()
