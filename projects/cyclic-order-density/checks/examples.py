"""Direct subgroup enumeration for small fields containing the needed roots."""
from fractions import Fraction
from itertools import product
from math import gcd, lcm

def case(n, primes, k):
    roots = []
    for p in primes:
        roots.append(next(a for a in range(2,p)
                         if pow(a,n,p)==1 and all(pow(a,i,p)!=1 for i in range(1,n))))
    factor = [tuple(product(range(p),range(n))) for p in primes]
    generators = {}
    for g in product(*factor):
        for v in product(range(n), repeat=k):
            h = [(0,0) for _ in primes]
            sub = []
            i = 0
            while True:
                sub.append(tuple(h)+tuple(i*x%n for x in v))
                i += 1
                h = [((a+pow(r,b,p)*c)%p,(b+d)%n)
                     for (a,b),(c,d),r,p in zip(h,g,roots,primes)]
                if all(t==(0,0) for t in h) and all(i*x%n==0 for x in v):
                    break
            s = frozenset(sub)
            assert len(s)==i
            generators[s]=generators.get(s,0)+1
    def phi(m):
        return sum(gcd(i,m)==1 for i in range(1,m+1))
    assert all(phi(len(s))==r for s,r in generators.items())
    actual = Fraction(sum(len(s) in (1,n) for s in generators),len(generators))
    lim = Fraction(1)
    for p in primes:
        common = p*n - (p-1)
        lim *= Fraction(common,common+1)
    def counts():
        orders=[1]
        for p in primes:
            block=[1]+[p]*(p-1)+[n//gcd(j,n) for j in range(1,n) for _ in range(p)]
            orders = [lcm(a,b) for a in orders for b in block]
        for _ in range(k):
            orders=[lcm(a,n//gcd(j,n)) for a in orders for j in range(n)]
        return orders
    oo = counts()
    den = sum(Fraction(1,phi(i)) for i in oo)
    num = sum(Fraction(1,phi(i)) for i in oo if i in (1,n))
    assert den == len(generators) and num/den == actual
    assert sum(Fraction(1,phi(lcm(n,i))) for i in oo if lcm(n,i)==n) / sum(
           Fraction(1,phi(lcm(n,i))) for i in oo) == lim
    print(n,primes,k,len(oo),len(generators),actual,lim)

print("n, prime list, k, order, #cyclic, actual, limit")
for n,ps in [(3,[7]),(4,[5]),(6,[7]),(8,[17]),(9,[19]),(3,[7,13])]:
    for k in range(3):
        case(n,ps,k)
