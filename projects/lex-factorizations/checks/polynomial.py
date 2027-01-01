"""A symbolic check of the two factorization polynomials. Requires SymPy."""
from functools import cache
from itertools import product
from sympy import Symbol, expand, factor

p = Symbol('p')


@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if not k or k == n:
        return 1
    return expand(gaussian(n-1, k-1) + p**k * gaussian(n-1, k))


@cache
def lattice(columns):
    """Sum Birkhoff's formula over all column heights for a subgroup."""
    total = 0
    for heights in product(*(range(c+1) for c in columns)):
        term = 1
        for c, h, t in zip(columns, heights, heights[1:] + (0,)):
            term *= p**(t*(c-h)) * gaussian(c-t, h-t)
        total += term
    return expand(total)


def mobius(c):
    return (-1)**c * p**(c*(c-1)//2)


a, b = 0, 0
for j in range(4):
    a += gaussian(3, j) * mobius(3-j) * lattice((3, j))**2
    b += gaussian(3, j) * (mobius(4-j) * lattice((j+1, 1))**2 +
                           p**(3-j) * mobius(3-j) * lattice((j+1, 1, 1))**2)
    print("j", j, "lattice sizes", lattice((3, j)), lattice((j+1, 1)), lattice((j+1, 1, 1)))
for name, poly in [('A', a), ('B', b), ('B-A', b-a)]:
    print(name, expand(poly), "value at 2", poly.subs(p, 2))
print("difference factored", factor(b-a))
print("shifted difference", expand((b-a).subs(p, p+2)))
