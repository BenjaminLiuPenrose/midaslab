"""Direct subgroup lattice checks, independent of the count formula."""
from fractions import Fraction
from math import gcd


def counts(m, p, a, action):
    n = p**a
    assert gcd(m, n) == 1 and pow(action, p, m) == 1 and gcd(action-1, m) == 1
    # Index x + m*i represents (x,i).
    def product(u, v):
        i, x = divmod(u, m)
        j, y = divmod(v, m)
        return (x + pow(action, i, m)*y) % m + m*((i+j) % n)
    els = range(m*n)
    table = [[product(u,v) for v in els] for u in els]

    def closure(gens):
        seen = {0}
        q = [0]
        for x in q:
            for g in gens:
                z = table[x][g]
                if z not in seen:
                    seen.add(z)
                    q.append(z)
        return frozenset(seen)

    cyc = {closure((g,)) for g in els}
    trivial = frozenset([0])
    nodes = {trivial}
    todo = [(trivial, ())]
    for old, gens in todo:
        rest = set(els) - old
        while rest:
            x = rest.pop()
            # Members of x*old generate the same extension.
            rest.difference_update(table[x][u] for u in old)
            enlarged = closure(gens + (x,))
            if enlarged not in nodes:
                nodes.add(enlarged)
                todo.append((enlarged, gens+(x,)))
    assert cyc <= nodes
    ds = [d for d in range(1,m+1) if m % d == 0]
    assert (len(cyc),len(nodes)) == (a*len(ds)+m, a*len(ds)+sum(ds))
    print('m p a action', m,p,a,action,'order',m*n,'cyclic',len(cyc),'total',len(nodes))
    return Fraction(len(cyc),len(nodes))


x = counts(121,2,1,-1)
y = counts(7,3,1,2)
assert x*y == Fraction(279,340)
print("Product degree by coprime multiplicativity", x*y)
counts(15,2,3,-1)
counts(7,3,3,2)
