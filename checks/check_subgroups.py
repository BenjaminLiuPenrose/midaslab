"""Independent finite check via cyclic generation and explicit sumsets.

Only the standard library is required. This script reads neither the Lean
mask tables nor any output of the partition formulas. It checks the example
of order 64 and is independent of the general proof.
"""

from collections import Counter, deque
from itertools import combinations, product


def check(bases):
    """Return subgroup count, diamonds by section size and convex count."""
    elements = list(product(*map(range, bases)))
    index = {x: i for i, x in enumerate(elements)}
    table = [
        [index[tuple((a + b) % m for a, b, m in zip(u, v, bases))] for v in elements]
        for u in elements
    ]

    def cyclic(x):
        subgroup = {0}
        y = x
        while y:
            subgroup.add(y)
            y = table[y][x]
        return frozenset(subgroup)

    def join(h, k):
        return frozenset(table[x][y] for x in h for y in k)

    # Every subgroup is a sum of cyclic subgroups.
    cyclics = {cyclic(x) for x in range(len(elements))}
    subgroups = {cyclic(0)}
    queue = deque(subgroups)
    while queue:
        h = queue.popleft()
        for k in cyclics:
            if k <= h:
                continue
            span = join(h, k)
            if span not in subgroups:
                subgroups.add(span)
                queue.append(span)

    # For an incomparable pair, its meet and join are fixed. Find every
    # possible third middle subgroup. Each diamond is encountered three times.
    counts = Counter()
    for h, k in combinations(subgroups, 2):
        if h <= k or k <= h:
            continue
        bottom = h & k
        top = join(h, k)
        for middle in subgroups:
            if (middle & k == bottom and middle & h == bottom
                    and join(middle, k) == top and join(middle, h) == top):
                counts[len(top) // len(bottom)] += 1

    if any(c % 3 for c in counts.values()):
        raise ArithmeticError("Incomplete diamond orbit")

    # Separately count rank-two elementary abelian quotients.
    convex = sum(
        1 for h in subgroups for k in subgroups
        if h <= k and len(k) == 4 * len(h) and all(table[x][x] in h for x in k)
    )
    return len(subgroups), {m: c // 3 for m, c in sorted(counts.items())}, convex


if __name__ == "__main__":
    for bases in ((4, 4, 4), (8, 2, 2, 2)):
        size, counts, convex = check(bases)
        print(bases, "subgroups", size, "diamonds by section size", counts,
              "total", sum(counts.values()), "convex", convex)
