"""Compare direct set products with the divisor formula, including nonsplit data."""
from fractions import Fraction as F
from math import gcd, lcm
from functools import lru_cache

def phi(n):
    return sum(gcd(i,n)==1 for i in range(1,n+1))

def primes(n):
    for i in range(2,n+1):
        if n%i==0:
            yield i
            while n%i==0:
                n//=i

def trial(m,n,h,l):
    one=(0,0)
    def mul(x,y):
        i,u=x
        j,v=y
        return ((i+pow(h,u,m)*j+l*((u+v)//n))%m,(u+v)%n)
    @lru_cache(None)
    def powers(x):
        z=[one]
        while True:
            t=mul(z[-1],x)
            if t==one:
                return z
            z.append(t)
    def order(x):
        return len(powers(x))
    def power(x,j):
        return powers(x)[j%order(x)]
    def ratio(x,y):
        return mul(x,power(y,-1))
    def test(x,y,r,s):
        d=gcd(r,s)
        X,Y=power(x,r//d),power(y,s//d)
        b=lcm(order(power(x,r)),order(power(y,s)))
        M=order(power(ratio(X,Y),b))
        C=ratio(mul(x,y),mul(y,x))
        def D(i):
            return power(ratio(power(X,i),power(Y,i)),b)
        return power(C,b*M)==one and D(M)==one and all(D(M//p)!=one for p in primes(M))

    def pair(A,B):
        return {mul(x,y) for x in A for y in B}
    cyclic={frozenset(powers((i,j))) for i in range(m) for j in range(n)}
    direct=F(sum(pair(A,B)==pair(B,A) for A in cyclic for B in cyclic),len(cyclic)**2)
    rows=[]
    for r in range(1,n+1):
        if n%r==0:
            for i in range(m):
                x=mul((i,0),power((0,1),n//r)) if n>1 else ((i+l)%m,0)
                rows.append((x,r,F(phi(r),phi(order(x)))))
    denom=sum(w for _,_,w in rows)
    assert denom==len(cyclic)
    answer=sum(w*v for x,r,w in rows for y,s,v in rows if test(x,y,r,s))/denom**2
    assert direct==answer,(m,n,h,l,direct,answer)
    return answer

total=0
for m in range(1,9):
    for n in range(1,9):
        for h in range(m):
            if (pow(h,n,m)-1)%m:
                continue
            for l in range(m):
                if l*(h-1)%m:
                    continue
                q=trial(m,n,h,l)
                total+=1
                if (m,n,h,l) in [(4,2,3,0),(4,2,3,2),(8,2,7,4),(6,3,1,3),(8,4,3,4)]:
                    print(m,n,h,l,q)
print("agreements",total)
print("ZM(35,6,9) direct and formula",trial(35,6,9,0))
