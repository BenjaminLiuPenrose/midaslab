# Independent finite examples, not part of the proof.
from itertools import product, combinations
from math import comb, factorial
from collections import Counter

class Finite:
    def __init__(self,quat,twos,odd):
        self.q,self.n,self.odd=quat,twos,odd
        self.el=list(product(range(4 if quat else 1),range(2 if quat else 1),
                             range(2**twos),*[range(i) for i in odd]))
        self.m=len(self.el)
        pos={x:i for i,x in enumerate(self.el)}
        def mul(x,y):
            a,b,c,*v=x
            d,e,f,*w=y
            return pos[((a+(-1)**b*d+2*b*e)%4,(b+e)%2,c^f,
                        *((v[i]+w[i])%m for i,m in enumerate(odd)))]
        self.op=[[mul(x,y) for y in self.el] for x in self.el]
        self.bottom=frozenset([0])
        self.top=frozenset(range(self.m))
        self.cycs=[]
        for x in range(self.m):
            t={0}
            y=x
            while y:
                t.add(y)
                y=self.op[y][x]
            self.cycs.append(frozenset(t))
        self.subs={self.bottom}
        todo=[self.bottom]
        while todo:
            u=todo.pop()
            for x in self.top-u:
                t=self.adjoin(u,x)
                if t not in self.subs:
                    self.subs.add(t)
                    todo.append(t)
        self.props=self.subs-{self.top}
        self.masks={s:sum(1<<i for i in s) for s in self.subs}
    def adjoin(self,u,x):
        # All subgroups normal in these examples.
        return frozenset(self.op[a][b] for a in u for b in self.cycs[x])
    def covers(self,k,cut=None):
        prop=[self.masks[t] for t in self.props if cut is None or self.m<=cut*len(t)]
        top=self.masks[self.top]
        ans=0
        for c in combinations(prop,k):
            u=0
            v=top
            for t in c:
                u|=t
                v&=t
            if u==top and (cut is None or v==1):
                ans+=1
        return ans
    def epi(self,sourceQ,dims):
        op=self.op
        h=Counter()
        if not sourceQ:
            h[self.bottom]=1
        else:
            for i,j in product(self.top,repeat=2):
                s=op[i][i]
                if op[s][s]==0 and op[j][j]==s and op[j][i]==op[op[i][s]][j]:
                    h[self.adjoin(self.cycs[i],j)]+=1
        for d in dims:
            t=Counter()
            for r,v in h.items():
                for x in self.top:
                    if d%len(self.cycs[x])==0 and all(op[a][x]==op[x][a] for a in r):
                        t[self.adjoin(r,x)]+=v
            h=t
        return h[self.top]

for n in range(2):
    # Every quotient of Q8 times an elementary 2-group is elementary or
    # Q8 times an elementary 2-group. Tabulate just these targets.
    g=Finite(True,n,[])
    table=[]
    for q in (False,True):
        for a in range(n+1 if q else n+3):
            t=Finite(q,a,[])
            k,rem=divmod(t.epi(True,[2]*n),t.epi(q,[2]*a))
            assert rem==0
            table.append((t,k))
    assert sum(k for _,k in table)==len(g.subs)
    for r in range(3,7):
        b=factorial(r)
        M=sum(k for t,k in table if 1<t.m<=b)
        val=sum(sum(k*t.covers(j,b) for t,k in table if t.m<=b**j)*
                comb(len(g.props)-M,r-j) for j in range(r+1))
        direct=g.covers(r)
        assert val==direct
        print('Q8 x E2^%d, r=%d: direct=%d table=%d'%(n,r,direct,val))
for odd,r in [([5],4),([3,3],3),([3,3],4),([3,9],4),([3,9],5)]:
    g=Finite(True,0,odd)
    # Only 3 and 5 can be odd factors in this test.
    oddQ=[min(d,(5 if d==5 else 3)**((r-2)//(4 if d==5 else 2))) for d in odd]
    t=Finite(r>3,0 if r>3 else 2,oddQ)
    val=sum(t.covers(i)*comb(len(g.props)-len(t.props),r-i) for i in range(r+1))
    direct=g.covers(r)
    print('Q8 x',odd,'r',r,'proper',len(g.props),'direct',direct,'power formula',val)
    assert val==direct
