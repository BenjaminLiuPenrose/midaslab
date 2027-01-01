"""Check the D8 illustration by examining all 256 subsets of the group."""
from collections import Counter
from fractions import Fraction
from itertools import product

G = list(product(range(4), range(2)))
identity = (0, 0)


def mul(x, y):
    a, b = x
    c, d = y
    return ((a + (-1)**b * c) % 4, (b + d) % 2)


def products(H, K):
    return {mul(x, y) for x in H for y in K}


# In a finite group every nonempty subset closed under products is a subgroup.
subsets = [{g for i, g in enumerate(G) if mask & (1 << i)} for mask in range(256)]
lattice = [H for H in subsets if identity in H and products(H, H) == H]
assert len(lattice) == 10
rows = Counter()
for H in lattice:
    inside = [X for X in lattice if X <= H]
    failed = sum(products(X, Y) != products(Y, X) for X in inside for Y in lattice)
    prob = 1 - Fraction(failed, len(inside) * len(lattice))
    rows[len(inside), failed, prob] += 1
expected = {
    (1, 0, Fraction(1)): 1,
    (2, 0, Fraction(1)): 1,
    (3, 0, Fraction(1)): 1,
    (2, 2, Fraction(9, 10)): 4,
    (5, 4, Fraction(23, 25)): 2,
    (10, 8, Fraction(23, 25)): 1,
}
assert rows == expected
for (size, bad, value), count in sorted(rows.items()):
    print(f'{count} choice(s) of H, |L(H)| = {size}, {bad} failures, sd(H,D8) = {value}')
