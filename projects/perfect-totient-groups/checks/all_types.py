"""Independent abelian check using every partition, with no rank shortcut."""
from functools import cache
from itertools import product
from math import gcd, prod

BOUND = 349_695


def prime_powers(n):
    p = 2
    while p * p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            yield p, a
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n, 1


@cache
def partitions(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(least, n + 1)
                 for tail in partitions(n - i, i))


@cache
def primary_types(p, a):
    # In a cyclic group of order c the kernel of multiplication by u
    # has gcd(c,u) elements. Exclude the kernel at u = exponent / p.
    result = []
    for parts in partitions(a):
        cyclic = tuple(p**i for i in parts)
        u = cyclic[-1] // p
        kernel = prod(gcd(u, c) for c in cyclic)
        result.append((cyclic, p**a - kernel))
    return result


def main():
    # Subtract phi(d) for proper divisors d using sum_{d|n} phi(d) = n.
    phi = list(range(BOUND + 1))
    total = [0] * (BOUND + 1)
    total[1] = 1
    tested = 0
    hits = []
    for n in range(1, BOUND + 1):
        for multiple in range(2 * n, BOUND + 1, n):
            phi[multiple] -= phi[n]
        if n > 1:
            total[n] = n + total[phi[n]]
        if total[phi[n]] == n:
            continue
        options = (primary_types(p, a) for p, a in prime_powers(n))
        for group in product(*options):
            tested += 1
            m = prod(count for _, count in group)
            if total[m] == n:
                factors = tuple(c for block, _ in group for c in block)
                hits.append((n, m, factors))
    assert tested == 796_417, tested
    assert hits == [(349_695, 235_008, (3, 3, 5, 19, 409))], hits
    print("Abelian types checked at non-PT orders through", BOUND, "=", tested)
    print("All matches (order, group totient, cyclic factors)", hits)


if __name__ == "__main__":
    main()
