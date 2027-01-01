"""Independent subgroup generation and explicit sumsets. Standard library only."""
from collections import Counter
from itertools import product


def enumerate_pairs(moduli):
    elements = list(product(*map(range, moduli)))
    index = {x: i for i, x in enumerate(elements)}
    table = [[index[tuple((a + b) % n for a, b, n in zip(x, y, moduli))]
              for y in elements] for x in elements]

    def add(h, k):
        return frozenset(table[x][y] for x in h for y in k)

    def cyclic(x):
        subgroup = {0}
        y = x
        while y:
            subgroup.add(y)
            y = table[y][x]
        return frozenset(subgroup)

    gens = {cyclic(x) for x in range(len(elements))}
    lattice = {frozenset([0])}
    pending = list(lattice)
    while pending:
        h = pending.pop()
        for k in gens:
            new = add(h, k)
            if new not in lattice:
                lattice.add(new)
                pending.append(new)

    sizes = Counter((len(h), len(k)) for h in lattice for k in lattice
                    if len(add(h, k)) == len(elements))
    print(moduli, "subgroups", len(lattice), "factorizations", sum(sizes.values()))
    print(sorted(sizes.items()))
    return len(lattice), sum(sizes.values())


if __name__ == "__main__":
    assert enumerate_pairs((4, 4, 4)) == (129, 4387)
    assert enumerate_pairs((8, 2, 2, 2)) == (169, 7371)
