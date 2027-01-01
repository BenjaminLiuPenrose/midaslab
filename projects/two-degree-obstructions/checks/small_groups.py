"""Independent checks of the small groups in the paper, using only Python."""
from fractions import Fraction
from itertools import product

def check(m, expected_size, expected_values):
    # Encode S3 by the affine maps u -> (-1)^j u + i over F3.
    group = frozenset(product(range(3), range(2), range(m)))
    unit = (0, 0, 0)
    def mul(a, b):
        i, j, k = a
        r, s, t = b
        return ((i + (-1)**j * r) % 3, (j + s) % 2, (k + t) % m)

    def prod(A, B):
        return frozenset(mul(a, b) for a in A for b in B)

    bottom = frozenset([unit])
    subgroups = {bottom}
    queue = [bottom]
    while queue:
        A = queue.pop()
        for x in group - A:
            B = A | {x}
            while (C := prod(B, B)) != B:
                B = C
            if B not in subgroups:
                subgroups.add(B)
                queue.append(B)
    assert len(subgroups) == expected_size
    partners = {A: sum(prod(A,B) == prod(B,A) for B in subgroups) for A in subgroups}
    def degree(H):
        inside = [A for A in subgroups if A <= H]
        return Fraction(sum(partners[A] for A in inside), len(inside)*len(subgroups))
    probabilities = sorted({degree(H) for H in subgroups})
    assert len(probabilities) == expected_values
    if expected_values == 2:
        assert probabilities == [Fraction(5,6), 1]
    X = frozenset([unit, (0,1,0)])
    if m == 2:
        assert sum(len(H)==2 and any(j for i,j,k in H) for H in subgroups)==6
        assert sum(len(H)==4 for H in subgroups)==3
        assert sum(len(H)==6 for H in subgroups)==3
        assert 6*2+3 == len(subgroups)-1
    if m == 3:
        U = frozenset(g for g in group if not g[1])
        lines = [A for A in subgroups if A <= U and len(A)==3]
        assert len(lines)==4
        assert sum(prod(L,X)!=prod(X,L) for L in lines)==2
    print(f"S3 x C{m}, {len(subgroups)} subgroups, {len(probabilities)} values", *(str(v) for v in probabilities))

for params in [(1,6,2),(2,16,4),(3,14,6),(5,12,2)]:
    check(*params)
