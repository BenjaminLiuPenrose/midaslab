"""Test the characterization and the supplemental matrix models, with no dependencies."""
from itertools import combinations, product
from math import lcm

def check(p,k,lines,full):
    # The indexed forms are a+tb, 0<=t<p, then b.
    n=p+1
    m=p**k
    pairs=[(i,i+s) for s in range(1,n) for i in range(n-s)]
    pos={ij:h for h,ij in enumerate(pairs)}
    chains=[[(pos[i,h],pos[h,j]) for h in range(i+1,j)] for i,j in pairs]
    zero=(0,)*len(pairs)
    letters=lines+(lines[0],)*(p-len(lines))
    x=tuple(int(t<p) for t in letters)+zero[p:]
    y=tuple(t if t<p else 1 for t in letters)+zero[p:]
    def mul(u,v):
        return tuple((a+b+sum(u[l]*v[r] for l,r in links))%m
                     for a,b,links in zip(u,v,chains))
    def power(a,k):
        r=zero
        while k:
            if k%2: r=mul(r,a)
            k//=2
            if k: a=mul(a,a)
        return r
    def order(u):
        r=1
        while u!=zero:
            u=power(u,p)
            r*=p
            assert r<=p*m
        return r
    def outside(u):
        return all(u[i]%p for i in range(p))
    def inside(u):
        return all(u[i]%p==0 for i in range(p))
    def expected(u):
        if not inside(u):
            return p*m if outside(u) else m
        ans=1
        while any((a*ans)%m for a in u): ans*=p
        return ans
    if not full:
        for i,j in product(range(p),repeat=2):
            u=mul(power(x,i),power(y,j))
            assert expected(u)==order(u)
            v=mul(power(y,j),power(x,i))
            assert expected(v)==order(v)
        return
    # Enumerate the generated subgroup, tracking the quotient and its p+1 lines.
    seen={zero:(0,0)}
    queue=[zero]
    for u in queue:
        a,b=seen[u]
        for v,ij in [(x,((a+1)%p,b)),(y,(a,(b+1)%p))]:
            w=mul(u,v)
            if w in seen: assert seen[w]==ij
            else:
                seen[w]=ij
                queue.append(w)
    os={u:order(u) for u in queue}
    assert all(o==expected(u) for u,o in os.items())
    count=sum(inside(u) or outside(u) for u in queue)
    assert count*p*p==len(queue)*(p*p-len(lines)*(p-1))
    if len(queue)<=512:
        bad=set()
        for u in queue:
            a,b=seen[u]
            for v in queue:
                if lcm(os[u],os[v])%os[mul(u,v)]:
                    c,d=seen[v]
                    # Every offending pair generates by Frattini.
                    assert (a*d-b*c)%p
                    bad.add(u)
        assert bad
        for u in queue:
            v=zero
            good=True
            for _ in range(os[u]):
                v=mul(v,u)
                if v in bad:
                    good=False
                    break
            assert good==(inside(u) or outside(u))
    return len(queue),count

for p,k in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(5,2)]:
    for t in range(2,p+1):
        cases=list(combinations(range(p+1),t))
        full=p<3 or (p==3 and k==1)
        outcomes=[check(p,k,ls,full) for ls in cases]
        print('p',p,'k',k,'low',t,'patterns',len(cases),
              'group size, good count' if full else 'word tests', sorted(set(outcomes)) if full else 'pass')
