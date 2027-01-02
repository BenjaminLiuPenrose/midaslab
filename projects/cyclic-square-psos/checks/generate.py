"""Arithmetic generation for Square.answers. Input is a valuation, no size limit."""
from math import gcd, lcm, isqrt

def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))

def divisors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i

def block(p,e):
    s = x = 1
    for i in range(e):
        s = p*s + 1
        x = lcm(x,s)
    return x

def tree(k,lo,m,D):
    if m*m % D == 0:
        yield m
    if k == 0:
        return
    g = gcd(D,m*m)
    due = D//g
    # Each listed prime of the reduced denominator must occur later.
    # They contribute their p+1 factors to the final product of blocks.
    forced = [q for q in [2,3,5,7,11,13,17,19,23,31] if due % q == 0]
    if any(q <= lo for q in forced) or len(forced) > k:
        return
    needed = 1
    for q in forced:
        needed *= (q+1) & -(q+1)
    if (m*m//g) % needed:
        return
    # If the first compulsory prime is known, scan p up to that prime.
    pool = range(lo+2, min(forced)+2) if forced else divisors(m*m//g)
    for d in pool:
        if (m*m//g) % d:
            continue
        p = d-1
        if p <= lo or not prime(p):
            continue
        if due != 1 and any(due % i == 0 for i in range(2,p)):
            continue
        for e in range(1, 2**(k+1)-1):
            c = block(p,e)
            if c % 2**(k+1) != 0:
                yield from tree(k-1,p,m*p**e,D*c)

def answers(a):
    return sorted(tree(2*a,2,2**a,block(2,a)))

if __name__ == '__main__':
    for a in range(4):
        print(a,answers(a))
    print("block(2,256) > 10^6000",block(2,256)>10**6000)
