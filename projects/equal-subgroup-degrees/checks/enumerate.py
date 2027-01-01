"""Direct enumeration for three members of the family in the paper.

Generate all subgroups from the multiplication table and check HK = KH as sets.
No subgroup counts, conjugacy tests or classification formulas enter the enumeration.
"""
from fractions import Fraction
from itertools import product


def audit(p, m, expected):
    def multiply(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a + (-1)**b * e) % p, (b + f) % (2**m), (c + g) % 4, (d + h) % 2)


    elements = list(product(range(p), range(2**m), range(4), range(2)))
    index = {x: i for i, x in enumerate(elements)}
    table = [[index[multiply(x, y)] for y in elements] for x in elements]
    group = range(len(elements))  # index 0 is the identity


    def generate(gens):
        # Positive words suffice in a finite group, since inverses are powers.
        seen = {0}
        stack = [0]
        while stack:
            x = stack.pop()
            for g in gens:
                y = table[x][g]
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return frozenset(seen)


    def all_subgroups():
        # Each subgroup occurs by adjoining a generating set one element at a time.
        trivial = generate(())
        seen = {trivial}
        stack = [(trivial, ())]
        while stack:
            H, gens = stack.pop()
            for x in group:
                if x not in H:
                    new_gens = gens + (x,)
                    K = generate(new_gens)
                    if K not in seen:
                        seen.add(K)
                        stack.append((K, new_gens))
        return seen


    def products(H, K):
        return {table[x][y] for x in H for y in K}


    def count(label, subgroups):
        yes = sum(products(H, K) == products(K, H)
                  for H in subgroups for K in subgroups)
        total = len(subgroups)**2
        ratio = Fraction(yes, total)
        print(f"{label}: {len(subgroups)} subgroups, {yes}/{total} = {ratio}")
        return ratio


    print(f"Order {len(group)}, p = {p}, m = {m}")
    assert all(table[x][0] == table[0][x] == x and 0 in table[x] for x in group)
    assert all(table[table[x][y]][z] == table[x][table[y][z]]
               for x, y, z in product(group, repeat=3))
    cyclic = {generate((x,)) for x in group}
    all_subs = all_subgroups()
    assert cyclic <= all_subs
    assert all(products(H, H) == H for H in all_subs)
    csd = count("Cyclic", cyclic)
    sd = count("All", all_subs)
    assert csd == sd == expected


if __name__ == "__main__":
    audit(3, 2, Fraction(5, 6))
    audit(5, 2, Fraction(11, 16))
    audit(3, 3, Fraction(29, 32))
