# Minimal order in Tărnăuceanu's perfect totient group question

**Written proof for review, with a reproducible elementary integer enumeration.** This argument is separate from the Lean formalization. No group catalogue is used.

Write $T(x)=x+\varphi(x)+\cdots+1$ for the sum ending at the first 1, so $T(1)=1$. For a finite group $G$, let $n=|G|$, $e=\exp(G)$, and $m=|\{g\in G:o(g)=e\}|$. The conditions are
$$
m>0,\qquad T(m)=n,\qquad T(\varphi(n))\ne n.
$$
The least possible $n$ is **8019**. The lower bound applies to all finite groups.

## Arithmetic reduction

An element of order $e$ exists since $m>0$. By Lagrange and Cauchy, $\operatorname{rad}(n)\mid e\mid n$, where $\operatorname{rad}(n)$ is the product of the distinct prime divisors of $n$. If $e=n$ the group is cyclic and $m=\varphi(n)$, impossible. This also excludes $e=1$. If $e=2$ then $m=n-1$. For $n=2$ the sum is only 1, and for $n>2$ the group has even order, so $n-1\ge3$ and $\varphi(n-1)\ge2$, giving $T(m)>n$.

For $e>2$, the $m$ full-order elements partition into generator sets of cyclic subgroups of order $e$. Thus $\varphi(e)\mid m$ and $m$ is even. Since $m\le n$, it suffices to enumerate even $m$ from 2 through 8018 and keep $n=T(m)<8019$ with $T(\varphi(n))\ne n$. For each, retain precisely the proper divisors $e$ of $n$ divisible by $\operatorname{rad}(n)$ with $\varphi(e)\mid m$.

The complete table from [screen.py](checks/screen.py) follows. Its sole arithmetic ingredients are trial division, $\varphi(a)=a\prod_{p\mid a}(1-1/p)$ and summation. Each listed $m>n/2$.

| $n$ | Factorization | $m$ | Possible $e$ |
| ---: | --- | ---: | --- |
| 735 | $3\cdot5\cdot7^2$ | 480 | 105 |
| 1083 | $3\cdot19^2$ | 756 | 57 |
| 1323 | $3^3\cdot7^2$ | 876 | 21 |
| 1375 | $5^3\cdot11$ | 800 | 55, 275 |
| 1539 | $3^4\cdot19$ | 1044 | 57 |
| 2079 | $3^3\cdot7\cdot11$ | 1440 | 231, 693 |
| 3375 | $3^3\cdot5^3$ | 2000 | 15, 75, 375 |
| 7203 | $3\cdot7^4$ | 5124 | 21, 147 |
| 7203 | $3\cdot7^4$ | 5220 | 21 |

## Elementary facts

**Central factors.** Suppose $p$ divides $n$ just once. The cyclic subgroup of order $e$ contains a Sylow $p$-subgroup $P$ and normalizes it, so the Sylow number divides $n/e$ and is 1 modulo $p$. If that forces uniqueness, every full-order element centralizes $P$, since the cyclic group it generates contains $P$. The centralizer has more than half the order of $G$, hence equals $G$. In particular $P$ is central.

**Small prime-power orders.** A group $D$ of order $p^3$ for odd $p$ has $p^3-1$ full-order elements if its exponent is $p$, and $p^3-p^2$ otherwise. Only exponent $p^2$ needs proof, since exponent $p^3$ gives a cyclic group. Take $C\le D$ cyclic of order $p^2$, normal by index $p$ in a $p$-group. Its subgroup $C^p$ of order $p$ is normal and central, since conjugation by $D$ on it has image of order dividing both $p^3$ and $p-1$. The group $D/C^p$ has order $p^2$ and is abelian. Thus commutators are central of exponent dividing $p$. The $p$th-power map is a homomorphism since in the class-two product formula the commutator has exponent $\binom p2$, divisible by $p$. Every $p$th power lies in $C$ since $|D/C|=p$, and has order dividing $p$, so the image is $C^p$. Its kernel has order $p^2$, giving the count.

**A congruence.** Suppose $G=P Q$ with $P$ normal of order a power of $p\ne 3$, exponent $p$, and $Q$ of order $27$, exponent $3$. Let $K=C_Q(P)$. Then
$$
m\equiv 1-|K|\pmod p\qquad\text{if }e=3p.
$$
Indeed $P$ acts by conjugation on the full-order elements, so modulo $p$ their number equals the number in $C_G(P)$. Here $C_G(P)=Z(P)\times K$. For $xy$ with $x\in P$ and $y\in Q$ to centralize $P$, conjugation on $P$ by $y$ must equal conjugation by $x^{-1}$. The common automorphism has order dividing both $3$ and $p$, hence is trivial. The number of full-order elements fixed by $P$ is therefore $(|Z(P)|-1)(|K|-1)$, and $p\mid |Z(P)|$.

## Exhaustion

**1083 and 7203.** The Sylow subgroup for the larger prime is normal of index 3 by Sylow's theorem. Every element of order $e$ lies outside it, so $m\le2n/3$. This is violated in all three rows.

**735.** The Sylow 5-subgroup $B$ is central since the Sylow number divides $735/105=7$ and is 1 modulo 5. A Sylow 7-subgroup $P$ is normalized by $PB$, so its Sylow number divides 3. Hence $P$ is normal. For any Sylow 3-subgroup $Q$ this gives $G=B\times(PQ)$ with coprime factor orders 5 and 147. A full-order element must have nonidentity $B$-coordinate and its $PQ$-coordinate must lie outside $P$. Thus $m\le4(147-49)=392$, a contradiction.

**1375, 1539 and 2079.** The Sylow subgroups for 11, for 19, and for both 7 and 11 respectively are central by the central factor argument. The corresponding $n/e$ divide 25, 27 and 9 respectively, and none of these has a divisor greater than 1 congruent to 1 modulo the relevant prime. Their product is a central cyclic subgroup of order 11, 19 or 77, with a Sylow subgroup of the remaining prime giving the direct complement. For direct factors of coprime orders the full-order count is multiplicative, because the order of a pair is the least common multiple of the two orders. Thus the remaining factors must have the following counts.

| $n$ | Remaining order | Required count | Possible count |
| ---: | ---: | ---: | --- |
| 1375 | 125 | $800/10=80$ | 124 or 100 |
| 1539 | 81 | $1044/18=58$ | 80, since exponent 3 |
| 2079 | 27 | $1440/60=24$ | 26 or 18 |

**1323.** The Sylow 7-subgroup $P$ is normal because its Sylow number divides 27 and is 1 modulo 7. Apply the congruence with $p=7$ and a Sylow 3-subgroup $Q$. Since $876\equiv1\pmod7$, it forces $7\mid|K|$, impossible since $|K|\mid 27$.

**3375.** The Sylow 5-subgroup $P$ is normal since no divisor of 27 greater than 1 is 1 modulo 5. Fix a Sylow 3-subgroup $Q$, of order 27 and exponent 3. Thus $G=PQ$.

If $\exp(P)>5$, precisely 100 elements have the maximum order in $P$ by the small prime-power count. The action of $Q$ on them has a fixed point, because $3\nmid100$. Thus $Q$ centralizes a cyclic subgroup of order 25 or 125. In the latter case it centralizes $P$. In the former case let $C$ be this normal subgroup of index 5 in $P$. The action on $P/C$ is trivial, since its automorphism group has order 4. Each $C$-coset is therefore $Q$-invariant and has 25 elements, so contains a $Q$-fixed point. Since $Q$ centralizes $C$, it fixes every element of the coset. Thus $G=P\times Q$ and $m=100\cdot26=2600$, impossible.

Suppose instead $\exp(P)=5$. The image of $Q$ in $\operatorname{Aut}(P)$ has order 1 or 3. For abelian $P$ this follows from $|\mathrm{GL}_3(5)|=124\cdot120\cdot100$. For nonabelian $P$, its center $Z$ has order 5, since a cyclic central quotient would make $P$ abelian. The action on $Z$ is trivial and $P/Z$ is elementary abelian of order 25. The induced image has order dividing $|\mathrm{GL}_2(5)|=24\cdot20$. The kernel of the action on $P/Z$ acts on each coset of $Z$ of size 5, so has a fixed point there and consequently fixes every element, as it fixes $Z$ pointwise. This proves the asserted image bound also in the nonabelian case. Now $|K|$ is 9 or 27. The congruence gives $m\equiv1-|K|\not\equiv0\pmod5$, contradicting $m=2000$.

## Attainment

For completeness, let $W=\mathbb F_3^3\rtimes C_3$ where a generator cycles the three coordinates. For $w=(v,j)$ with $j\ne0$, the cube is the diagonal vector with each entry the sum of the coordinates of $v$. Thus 36 elements have order 9, and the other 45 have order dividing 3. Put $G=W\times C_{99}$ of order 8019 and exponent 99. The cyclic factor has $\varphi(99)=60$ elements of order 99 and $\varphi(11)+\varphi(33)=30$ more with order divisible by 11. Consequently $m=81\cdot60+36\cdot30=5940$. The two chains begin
$$
5940\to1440\to384\to128,\qquad
\varphi(8019)=4860\to1296\to432\to144\to48\to16.
$$
From a power of two, the sum including that term is twice the power minus one. Hence $T(5940)=8019$ and $T(4860)=6811$. This nonabelian group attains the minimum.

## Least abelian order

This is an elementary argument with an exhaustive integer check, separate from the Lean proof of existence. Run `python3 checks/abelian.py` from the PT35 package. It uses the Python standard library and inspects every order from 1 through 349695, inclusive.

Let $G$ be a finite abelian group of order $n$. For each $p^a\parallel n$, write its Sylow $p$-subgroup as $\prod_i C_{p^{\lambda_i}}$ with $\lambda$ a nonincreasing partition of $a$. Let $r_p$ count the parts equal to $\lambda_1$. An element fails to attain order $p^{\lambda_1}$ in this subgroup exactly when each of the $r_p$ coordinates of largest order is divisible by $p$. Independent coordinates give a failure fraction $p^{-r_p}$. Since distinct Sylow subgroups have coprime orders, full order in all factors is necessary and sufficient to attain the group exponent. Thus
$$
m=\varphi(G)=n\prod_{p\mid n}(1-p^{-r_p}).
$$

If $\lambda_1=1$, then $r_p=a$. Otherwise $2r_p\le a$, and every positive $r\le a/2$ is realized by $r$ parts equal to 2 followed by $a-2r$ ones. This proves the list of possibilities used by the script. It also checks the list directly by generating every partition of each $1\le a\le18$, the maximum valuation since $2^{18}\le349695<2^{19}$.

Compute $T(1)=1$ and $T(x)=x+T(\varphi(x))$ for $x>1$ in increasing order. Exclude $n$ with $T(\varphi(n))=n$. For every other $n$ test $T(m)=n$ for the possible multiplicities. The choice $r_p=1$ at all primes can be skipped because $m=\varphi(n)$, even when the group is noncyclic. For every successful multiplicity tuple the script decodes all supporting partitions and asserts that the entire output is the single row below.

| Order $n$ | $m$ | $T(m)$ | $\varphi(n)$ | $T(\varphi(n))$ | Prime-power cyclic factors |
| ---: | ---: | ---: | ---: | ---: | --- |
| 349695 | 235008 | 349695 | 176256 | 260223 | 3, 3, 5, 19, 409 |

Thus the least abelian order is **349695**. The unique abelian witness at that order up to isomorphism is $C_3^2\times C_{38855}$.
