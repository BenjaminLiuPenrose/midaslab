from itertools import permutations
from collections import Counter

def examine(name, G, mul, unit):
    allG = frozenset(G)
    inv = {x: next(y for y in G if mul(x,y)==unit) for x in G}
    def row(x):
        cls = {mul(mul(g,x),inv[g]) for g in G}
        return frozenset(y for y in G if all(mul(y,t)==mul(t,y) for t in cls))
    rows = {x:row(x) for x in G}
    lat = {allG}
    for r in set(rows.values()):
        lat |= {c & r for c in lat}
    Z = allG.intersection(*lat)
    cuts = {a for a in lat if Z<a<allG and all(a<=b or b<=a for b in lat)}
    d = {x:len(r) for x,r in rows.items()}
    def H(t):
        return frozenset(x for x in G if d[x]>=t)
    got = set()
    for t in range(len(G)+1):
        a = H(t)
        k = len(a)
        if len(Z)<k<len(G) and len(H(k))==t and sum(d[x] for x in a)==sum(min(k,v) for v in d.values()):
            got.add(a)
    assert cuts==got
    print(name,len(G),'degrees',sorted(Counter(d.values()).items()),'lattice',len(lat),'breaks',sorted(map(len,cuts)))

for n in (1,2,3,4,5):
    examine('S'+str(n),list(permutations(range(n))),lambda a,b:tuple(a[i] for i in b),tuple(range(n)))
for n in range(2,17):
    examine('D'+str(2*n),[(i,j) for i in range(n) for j in range(2)],lambda a,b:((a[0]+(-1)**a[1]*b[0])%n,a[1]^b[1]),(0,0))
for p in (2,3,5):
    examine('UT3/'+str(p),[(x,y,z) for x in range(p) for y in range(p) for z in range(p)],lambda a,b:((a[0]+b[0])%p,(a[1]+b[1])%p,(a[2]+b[2]+a[0]*b[1])%p),(0,0,0))

# Heisenberg of order 27 extended by multiplication by 1+i on F9, i^2=-1
def ext(a,b):
    x,y,z,t=a
    u,v,w,s=b
    for _ in range(t):
        u,v,w=u-v,u+v,-w
    return ((x+u)%3,(y+v)%3,(z+w+x*v-y*u)%3,(s+t)%8)
examine('H27:C8',[(x,y,z,t) for x in range(3) for y in range(3) for z in range(3) for t in range(8)],ext,(0,0,0,0))
