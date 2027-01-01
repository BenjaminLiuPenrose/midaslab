"""Verify the least order of an abelian PT-group with non-PT order.

Run with Python 3.10 or later. Only the standard library is needed.
For each Sylow p-subgroup of order p**a, r counts its cyclic factors
of greatest order. The fraction of elements of full p-order is
1 - 1/p**r. The classification of finite abelian groups therefore
reduces the search to a finite enumeration of r for each p.
"""

from itertools import product

LIMIT = 349_695


def tables(limit):
    """Smallest prime divisors, Euler totients and sums through the first 1."""
    least = [0] * (limit + 1)
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if least[p]:
            continue
        for j in range(p, limit + 1, p):
            if not least[j]:
                least[j] = p
            phi[j] -= phi[j] // p

    total = [0] * (limit + 1)
    total[1] = 1
    for j in range(2, limit + 1):
        total[j] = j + total[phi[j]]
    return least, phi, total


def factors(n, least):
    """Yield (prime, valuation) in increasing order of prime."""
    while n > 1:
        p = least[n]
        a = 0
        while n % p == 0:
            a += 1
            n //= p
        yield p, a


def multiplicities(a):
    """All possible multiplicities of the largest part of a partition of a."""
    return (*range(1, a // 2 + 1), a)


def partitions(a, bound):
    """Generate every nonincreasing partition with parts at most bound."""
    if a == 0:
        yield ()
        return
    for k in range(min(a, bound), 0, -1):
        for rest in partitions(a - k, k):
            yield (k, *rest)


def types_by_multiplicity(a):
    """Regroup the actual abelian p-group types for a check of the search."""
    types = {}
    for parts in partitions(a, a):
        r = parts.count(parts[0])
        types.setdefault(r, []).append(parts)
    assert sorted(types) == list(multiplicities(a))
    return types


def search(limit):
    least, phi, total = tables(limit)
    # No prime valuation in the interval exceeds floor(log_2(limit)).
    types = {a: types_by_multiplicity(a) for a in range(1, limit.bit_length())}
    for n in range(1, limit + 1):
        if total[phi[n]] == n:
            continue
        fac = tuple(factors(n, least))
        if all(a == 1 for _, a in fac):
            continue  # Every abelian group of squarefree order is cyclic.
        for ranks in product(*(multiplicities(a) for _, a in fac)):
            if all(r == 1 for r in ranks):
                continue  # The group totient equals phi[n] in this case.
            m = n
            for (p, _), r in zip(fac, ranks):
                q = p**r
                assert m % q == 0
                m -= m // q
            if total[m] != n:
                continue
            # Decode every isomorphism type realizing the successful ranks.
            choices = [types[a][r] for (_, a), r in zip(fac, ranks)]
            for parts in product(*choices):
                group = tuple(p**k for (p, _), block in zip(fac, parts) for k in block)
                yield n, m, phi[n], total[phi[n]], group


def main():
    hits = list(search(LIMIT))
    expected = [(349_695, 235_008, 176_256, 260_223, (3, 3, 5, 19, 409))]
    assert hits == expected, hits
    print("Orders checked from 1 through", LIMIT)
    for n, m, phi_n, number_sum, group in hits:
        print("Minimum order", n)
        print("Cyclic factors of prime-power order", group)
        print("Group totient and its sum through the first 1", m, n)
        print("Euler totient and its sum through the first 1", phi_n, number_sum)
    print("Isomorphism types found", len(hits))


if __name__ == "__main__":
    main()
