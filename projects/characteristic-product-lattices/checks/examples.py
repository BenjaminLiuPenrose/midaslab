from itertools import permutations, product
def perm(n,even=False):
    L=[p for p in permutations(range(n)) if not even or sum(
        a>b for i,a in enumerate(p) for b in p[i+1:])%2==0]
    return [[L.index(tuple(x[i] for i in y)) for y in L] for x in L]
def times(A,B):
    return [[a*len(B)+b for a in x for b in y] for x in A for y in B]
def closure(T,S):
    seen={0}
    todo=[0]
    for a in todo:
        for b in S:
            t=T[a][b]
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return frozenset(seen)
def invariants(T):
    n=len(T)
    R=range(n)
    inv=[x.index(0) for x in T]
    cyc=[closure(T,[a]) for a in R]
    cls=[frozenset(T[T[x][a]][inv[x]] for x in R) for a in R]
    gens=[]
    while len(Q:=closure(T,gens))<n:
        gens.append(max((a for a in R if a not in Q),
                        key=lambda a: len(closure(T,gens+[a]))))
    def sig(a):return len(cyc[a]),len(cls[a])
    aut=[]
    for imgs in product(*[[b for b in R if sig(b)==sig(a)] for a in gens]):
        f={0:0}
        todo=[0]
        good=True
        for x in todo:
            for a,b in zip(gens,imgs):
                u,v=T[x][a],T[f[x]][b]
                if u not in f:
                    f[u]=v
                    todo.append(u)
                elif f[u]!=v:
                    good=False
                    break
            if not good:break
        if good and len(set(f.values()))==n:
            aut.append(f)
    assert aut
    small=set(cls)
    groups=[frozenset([0])]
    found=set(groups)
    for S in groups:
        for C in small:
            if C <= S:continue
            L=closure(T,S|C)
            if L not in found:
                found.add(L)
                groups.append(L)
    char=[S for S in groups if all(all(f[x] in S for x in S) for f in aut)]
    pairs=sum(1 for S in char for U in char if len(S)*len(U)==n and len(S&U)==1)
    return char,pairs,len(aut)

def cyclic(n):return [[(i+j)%n for j in range(n)] for i in range(n)]
D10=[[5*((x//5+y//5)%2)+(x+(-1)**(x//5)*y)%5 for y in range(10)] for x in range(10)]
for name,A,B in [('C3 x C9',cyclic(3),cyclic(9)),('S3 x D10',perm(3),D10),('S3 x A4',perm(3),perm(4,True))]:
    X,m,_=invariants(A)
    Y,n,_=invariants(B)
    Z,p,a=invariants(times(A,B))
    rectangles={frozenset(x*len(B)+y for x in S for y in U) for S in X for U in Y}
    print(name,'aut',a,'comp pairs (expected, actual)',m*n,p,'char (expected, actual)',
        len(rectangles),len(Z),'missing',len(rectangles-set(Z)),'extra',len(set(Z)-rectangles))
