"""Enumerate the necessary order, group totient, and exponent data below 8019."""
from math import prod

LIMIT = 8019


def primes(n):
    """Distinct prime divisors of a positive integer."""
    factors = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            factors.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        factors.append(n)
    return factors


def phi(n):
    for p in primes(n):
        n = n // p * (p - 1)
    return n


def total(m):
    s = m
    while m > 1:
        m = phi(m)
        s += m
    return s


def candidates():
    for m in range(2, LIMIT, 2):
        n = total(m)
        if n >= LIMIT or total(phi(n)) == n:
            continue
        rad = prod(primes(n))
        exps = [e for e in range(rad, n, rad) if n % e == 0 and m % phi(e) == 0]
        if exps:
            yield n, m, exps


def independent():
    """Use sum_{d|n} phi(d) = n and prime support via divisibility by a power."""
    totient = list(range(LIMIT))
    sums = [0] * LIMIT
    sums[1] = 1
    for i in range(1, LIMIT):
        for j in range(i + i, LIMIT, i):
            totient[j] -= totient[i]
        if i > 1:
            sums[i] = i + sums[totient[i]]
    for m in range(2, LIMIT, 2):
        n = sums[m]
        if n >= LIMIT or sums[totient[n]] == n:
            continue
        # bit_length(n) exceeds the largest possible prime valuation of n.
        exps = [e for e in range(2, n) if n % e == 0
                and pow(e, n.bit_length(), n) == 0 and m % totient[e] == 0]
        if exps:
            yield n, m, exps


if __name__ == "__main__":
    rows = sorted(candidates())
    expected = [
        (735, 480, [105]), (1083, 756, [57]), (1323, 876, [21]),
        (1375, 800, [55, 275]), (1539, 1044, [57]), (2079, 1440, [231, 693]),
        (3375, 2000, [15, 75, 375]), (7203, 5124, [21, 147]), (7203, 5220, [21]),
    ]
    assert rows == sorted(independent()) == expected
    assert all(2*m > n for n, m, _ in rows)
    print("All candidates below 8019, verified by two enumerations")
    for row in rows:
        print(*row)
