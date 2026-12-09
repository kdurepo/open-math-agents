"""Reproducible worst-case check for explicit BUSY resolution elimination.

F = (z_1 or ... or z_n) and AND_i ((not z_i or x_i) and
(not z_i or y_i)).
After eliminating z_1,...,z_j, the distinct clauses are the
2**j choices of x_i or y_i for i <= j, each joined with the
remaining z variables, plus the 2*(n-j) unprocessed binary clauses.
All 2**n final clauses are distinct, non-tautological and equal width.
This disproves a universal polynomial node-count bound for this
explicit representation and elimination order, not for all SAT solvers.
The original KoAT model keeps a=b=t=0 and does not encode these merges.
"""
from itertools import product


def instance(n):
    F = {frozenset(range(1, n + 1))}
    for i in range(1, n + 1):
        F.add(frozenset((-i, n + 2*i - 1)))
        F.add(frozenset((-i, n + 2*i)))
    return F


def eliminate(F, x):
    A = {c - {x} for c in F if x in c}
    B = {c - {-x} for c in F if -x in c}
    G = {c for c in F if x not in c and -x not in c}
    return G | {a | b for a, b in product(A, B)
                if not any(-v in a | b for v in a | b)}


if __name__ == "__main__":
    for n in (2, 4, 8, 12, 16):
        F = instance(n)
        initial = len(F)
        for i in range(1, n + 1):
            F = eliminate(F, i)
            assert len(F) == 2**i + 2*(n-i)
        assert len(F) == 2**n and all(len(c) == n for c in F)
        print(n, initial, len(F))
