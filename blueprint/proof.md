# Blueprint: the law of uniform subgroup orders

The full order law answers [Erdős Problem 1163][problem] under uniform
sampling of actual subgroups of the labelled symmetric group. The 1999
booklet places the arithmetic-structure question in 5.74 next to the
count and order-distribution questions in 5.73. Erdős and Turán used
“arithmetical structure” for prime-factor statements about the orders of
almost all permutations in their 1967 paper II.
[1999 booklet][booklet] · [Erdős and Turán, II][erdos-turan-ii]

This document gives the proofs of the seven theorems selected by
Comparator, following the Lean development. The distinct-order bounds
address the related reading that asks about the set of distinct attainable
orders, and the order laws do not use them.
Plasma AI wrote this account. The laws rest on Amir Sarid's critical family
and relative counting theorem. The vendored Erdős Problem 1162 counting proof
follows Sarid's mathematics and, in places, the statements and names of
lemmas in his Lean formalization.
[Sarid's manuscript][sarid]

**Conventions.** Write $S_n$ for the symmetric group on $n$ labelled
points, and draw $H$ uniformly from its actual subgroups. Each subgroup
has the same probability, and conjugate subgroups count separately.
Write $v_2(m)$ for the exponent of two in a positive integer $m$.
For the distinct-order result, write $D_n = \{|H| : H \le S_n\}$,
so each integer order counts once. Logarithms with an unspecified base
are natural.

## 1. The finite configuration law

The vendored modules
[ProfileWeights.lean](../vendor/erdos-1162/Erdos1162/ProfileWeights.lean),
[ConfigurationEmbedding.lean](../vendor/erdos-1162/Erdos1162/ConfigurationEmbedding.lean)
and [CountingFormula.lean](../vendor/erdos-1162/Erdos1162/CountingFormula.lean)
define and count the finite configurations.

Let $R = \lfloor n/2 \rfloor$, and let $G_R$ count the subspaces of the
binary vector space of dimension $R$. A configuration chooses a labelled
orbit arrangement, with a regular cyclic group of order two on each pair,
a regular Klein four-group or a dihedral group of order eight on each
four-point block, and an extraspecial group of order 32 on each eight-point
block. In odd degree it also has either a single fixed point or a natural
three-point $S_3$ action. Write $s=1$ for the three-point choice and
$s=0$ otherwise. Finally choose a binary subspace of dimension $j$ in
the $R$-dimensional space.

If $a,b,c,d$ count the pair, dihedral, Klein four and extraspecial
blocks respectively, then $a+2b+2c+4d+s=R$. The model order is
$2^{j+b+d}3^s$. The binary subspace contributes $j$ to the exponent
and each dihedral and extraspecial block contributes one from its central
kernel. Denote the model order law in degree $n$ by $Q_n$, using equal
weight for every labelled configuration.

The labelled orbit enumeration gives the exact number $M_n$ of
configurations. If $\varepsilon=n\bmod 2$, then

$$
M_n=n!\,G_R\,[y^R]\,(1+y/6)^\varepsilon\exp(y/2+y^2/6+y^4/384).
$$

In this expression each orbit type contributes a reciprocal normalizer
weight and a factorial for its multiplicity. The number of binary
subspaces is independent of the orbit profile and contributes $G_R$.

There is an equivalent sampling rule. For $r>0$, take independent Poisson
variables for $a,b,c,d$, with means $r/2,r^2/8,r^2/24,r^4/384$.
In even degree set $s=0$. In odd degree choose $s$ independently with
odds $r/6$ in favor of $s=1$. Condition on $a+2b+2c+4d+s=R$.
On that event the factors of $r$ in the joint mass contribute the
same $r^R$ to every profile, leaving exactly the labelled profile
weights. Draw the binary subspace independently and uniformly. This
gives the same distribution of the order $2^{j+b+d}3^s$.

The Challenge writes $Q_n$ as a finite weighted average. An admissible
profile has weight $(1/2)^a(1/8)^b(1/24)^c(1/384)^d(1/6)^s/(a!b!c!d!)$.
For each profile, the proportion of subspaces giving an order in the
event supplies its conditional probability. Summing these probabilities
with the profile weights and dividing by the sum of the weights gives
$Q_n$. Lean identifies this finite formula with the labelled configuration
law. [Explicit model](../Erdos1163/PalomarOrderModel.lean)

The atom lemmas in [OrderAtoms.lean](../Erdos1163/OrderAtoms.lean) express $Q_n(\{2^k3^s\})$ as
the conditional marker probability times the conditional probability of
$v_2=k$ in that sector. Every integer outside the forms $2^k$ and
$3\cdot 2^k$ has model mass zero.

## 2. Transferring the full order distribution

[OrderDistribution.lean](../Erdos1163/OrderDistribution.lean) uses the vendored configuration embedding and
the count `Erdos1162.subgroup_count_asymptotic_proved`.

Write $F_n$ for the number of subgroups of $S_n$. The vendored
development proves $F_n/M_n\to1$, with $M_n$ as in Section 1.
This is Sarid's leading term. The form used here is the relative
asymptotic. A configuration is full if its subspace has all the
projections needed for the prescribed orbit actions. The proportion
$\delta_n$ of configurations failing this condition tends to zero.
Full configurations inject into the actual subgroups, with subgroup
order equal to the model order. [Sarid's manuscript][sarid]

Let $V_n$ be the number of full configurations. For any set $A$ of
possible orders, the contribution of full configurations to the event
$\{|H|\in A\}$ can be matched on both sides of the injection. The two
uniform samples share a mass of at least $V_n/\max(M_n,F_n)$ on matching
configurations and subgroups. Thus

$$
\left|\Pr(|H|\in A)-Q_n(A)\right|
\le 1-\frac{V_n}{\max(M_n,F_n)}
\le \delta_n+\max(0,F_n/M_n-1).
$$

The right side tends to zero and is independent of $A$. This proves the
total-variation statement in its Lean form. For every positive tolerance,
all sufficiently large degrees meet it simultaneously for every set of
integer orders.

## 3. The parity law

[Model.lean](../Erdos1163/Model.lean) proves the parity statement for configurations, and
[Transfer.lean](../Erdos1163/Transfer.lean) takes it to all subgroups.

In even degree only $s=0$ occurs, so every model order is a power of
two. For odd $n=2R+1$, choose $r>0$ with
$R=r/2+r^2/3+r^4/96$. The polynomial on the right is continuous,
strictly increasing on the nonnegative reals and unbounded. It vanishes
at zero, so this positive root exists for $R\ge1$ and tends to infinity
with $R$.

At this $r$, the vendored degree estimate divides the probability
of the required rank in each sector $s=0,1$ by the modal mass of the
extraspecial Poisson count. Both ratios tend to $1/4$. Thus conditioning
on rank multiplies the prior marker odds $r/6$ by a ratio tending to one.
The conditioned probability of $s=1$ tends to one. In that sector every
model order is $3\cdot2^k$ for some $k$.

The finite transfer bound from Section 2 applies to the order event
specified by the parity of $n$. Its error tends to zero, so the same
probabilities tend to one for uniform subgroups. Combining the two
subsequences gives `uniform_subgroup_order`.

## 4. Gaussian fluctuations of the binary exponent

[Exponent.lean](../Erdos1163/Exponent.lean) transfers the vendored Gaussian theorem for
$\log_2|H|$ to $v_2(|H|)$. For $n\ge2$, let $r=r_n>0$ solve $\lfloor n/2\rfloor=r/2+r^2/3+r^4/96$,
the saddle equation of Section 3, and use

$$
\mu_n=3R/4+r_n^2/24-r_n/8,\qquad
\sigma_n=r_n/\sqrt{24}.
$$

The vendored theorem states that
$X_n=(\log_2|H|-\mu_n)/\sigma_n$ converges in distribution to the
standard normal. Put $Z_n=(v_2(|H|)-\mu_n)/\sigma_n$. On the event
from Section 3, the difference $\log_2|H|-v_2(|H|)$ is zero in even
degree and $\log_2 3$ in odd degree. Since $\sigma_n\to\infty$, the
absolute difference $|X_n-Z_n|$ converges to zero in probability.

For a real threshold $t$ and $\eta>0$, the probability of $Z_n\le t$
is at most $\Pr(X_n\le t+\eta)+\Pr(|X_n-Z_n|>\eta)$. It is at least
$\Pr(X_n\le t-\eta)-\Pr(|X_n-Z_n|>\eta)$.
The Gaussian distribution function is continuous. Taking the limit
bounds as $n\to\infty$, then letting $\eta$ tend to zero, proves
the limit at every $t$. The selected theorem
`uniform_subgroup_exponent_gaussian` includes existence of the positive
saddle sequence on degrees $n\ge2$. The saddle equation gives
$r_n=O(n^{1/4})$, hence $\mu_n\sim 3n/8$.

### The prime-factor law

The vendored concentration theorem gives $\log_2|H|/n\to3/8$ in
probability. Intersect the event that this ratio differs from $3/8$
by less than $1/8$ with the parity event of Section 3. Both events have probability
tending to one. If the exponent $k$ in the parity event were zero, the
order would be 1 or 3. In either case the ratio is at most $1/4$ for
$n\ge8$, so the intersection requires $k\ge1$. Unique factorization
now gives the prime-factor sets $\{2\}$ in even degree and $\{2,3\}$
in odd degree. This is `uniform_subgroup_prime_factors`.
[Order concentration](../vendor/erdos-1162/Erdos1162/OrderConcentration.lean) ·
[Prime-factor proof](../Erdos1163/PrimeFactors.lean)

## 5. A lower bound for distinct subgroup orders

[CycleOrders.lean](../Erdos1163/CycleOrders.lean),
[DistinctProducts.lean](../Erdos1163/DistinctProducts.lean) and
[PrimeBudget.lean](../Erdos1163/PrimeBudget.lean) give the construction. For any set $P$ of distinct primes with
$\sum_{p\in P}p\le n$, every subset $T\subseteq P$ gives a permutation
with a cycle of length $p$ for each $p\in T$ and all other points
fixed. The order of its cyclic subgroup is $\prod_{p\in T}p$.
Unique prime factorization gives $2^{|P|}$ distinct orders, so
$\log |D_n|\ge |P|\log 2$.

Set $y=\sqrt{n\log n}$ and $b=\sqrt{n/\log n}$, so that $by=n$
and $y/\log n=b$. For large $n$, $1<y\le n$ and both $y$
and $b$ grow without bound. Mathlib's form of Chebyshev's lower
estimate gives $\pi(\lfloor y\rfloor)\ge(\log 2/2)y/\log y$
for sufficiently large $y$. Since $\log y\le\log n$, there are at
least $(\log 2/2)b$ primes up to $y$.

Choose $k=\lfloor(\log 2/2)b\rfloor$ such primes. Their sum is
at most $ky\le by=n$. Eventually $(\log 2/2)b\ge2$, giving
$k\ge(\log 2/4)b$ after rounding down. The construction then gives

$$
\log |D_n|\ge \frac{(\log 2)^2}{4}\sqrt{\frac{n}{\log n}}
$$

for all sufficiently large $n$. This is `distinct_order_count_lower`.
The constant $(\log 2)^2/4$ is greater than $0.12$.
Erdős and Turán proved in 1968 that the number $W(n)$ of distinct
element orders has $\log W(n)\sim(2\pi/\sqrt{6})\sqrt{n/\log n}$.
Each element order is a cyclic subgroup order, so their result implies
the same lower bound with any constant below $2\pi/\sqrt{6}$.
Beals, Chang, Gasarch and Torán also remark that disjoint cycles of
prime lengths give $\log|D_n|=\Omega(\sqrt{n/\log n})$.
[Erdős and Turán, Theorem I][erdos-turan] ·
[Beals, Chang, Gasarch and Torán][bcgt]

## 6. Counting prime valuations with a common budget

The hypothesis of `distinct_order_count_upper_of_decomposition_proved` takes one
natural constant $B$ for all degrees $n$ and all $m\in D_n$. It assumes that
each $m$ has a representation with $R>0$ and integers $d_i\ge2$ such that

$$
m=R\prod_i(d_i!/2),\qquad \sum_i d_i\le Bn,\qquad
\sum_{p\text{ prime}} (p-1)v_p(R)\le Bn.
$$

This hypothesis gives a common budget across the prime ranges. Section 7
proves the matching unconditional upper bound using a budget for each range.
Another library reduction studies primitive actions in a block tree of the
subgroup. It keeps alternating socle factors as exact factorials and reduces
the common budget to one estimate for each nonalternating finite simple group
$T$. The prime weights of $|T|$ and $|\mathrm{Out}\,T|$ together must be at most
a constant times the smallest index of a proper subgroup of $T$. This
estimate remains a hypothesis of the reduction. Section 7 uses the separate
prime-range argument. The works below concern the orders of primitive groups
and the minimal permutation degrees of simple groups and their direct products.
[Maróti, Theorem 1.1][maroti] ·
[Guest, Morris, Praeger and Spiga, Table 4][minimum-degree] ·
[Easdown and Praeger, Theorem 3.1][direct-products]

Each $m\in D_n$ is a positive divisor of $n!$. Its prime exponents
determine it uniquely, vanish above $n$, and are at most $n$. Choose a
cutoff $2^L$ and record the exponents at all positions up to $2^L$
directly. The resulting list has at most $(n+1)^{2^L+1}$ possibilities.
Above the cutoff, put the primes in intervals $(2^j,2^{j+1}]$, with
$j\ge L$. In large degree we take $L\ge1$, so each of these primes is odd.

In range $j$, let $M_j$ be the number of primes up to $n$ in that interval
and $K_j=\lfloor Bn/2^j\rfloor$. At each prime $p$ in the range the factorial
contribution is $\sum_i v_p(d_i!)$, since dividing by two leaves odd prime
exponents unchanged. These values decrease weakly along the range by
Legendre's formula. Each is at most $K_j$ by the degree budget and the
inequality $v_p(d_i!)\le d_i/(p-1)$. The remainder exponents have total at
most $K_j$ because $p-1\ge2^j$ for each prime in the range. A weakly
decreasing list of length $M_j$ with entries in $[0,K_j]$ and a list of
that length with nonnegative entries of sum at most $K_j$ each have
$\binom{M_j+K_j}{K_j}$ possibilities. Thus there are at most
$\binom{M_j+K_j}{K_j}^2$ combined lists in range $j$.
Multiplying these finite bounds with the small-position bound gives an
upper bound for $|D_n|$. [Range count](../Erdos1163/ShellValuations.lean) ·
[Valuation encoding](../Erdos1163/OrderShellEncoding.lean)

Put $b=\sqrt{n/\log n}$ and $y=\sqrt{n\log n}$. Choose $2^L$ just below
$n^{1/8}$ and $2^J$ just below $y$, in the sense that each is the largest
dyadic power at most its target. The logarithm of the small-position bound
is at most $4b$ for large $n$. Since $2^{j+1}>n^{1/8}$ for $j\ge L$,
Chebyshev's upper estimate controls $M_j$ by a constant times
$2^j/\log n$. Also $Bn\le2B b2^J$ by $n=by$ and the definition of $J$.
Consequently there are constants $A,D>0$ such that

$$
M_j\le A b2^{j-J},\qquad K_j\le D b2^{J-j}.
$$

Use $d=|j-J|$. By symmetry of the binomial coefficient, we may put the
parameter with bound proportional to $b2^{-d}$ in the lower slot,
writing the coefficient as $\binom{u+v}{v}$. The other parameter $u$
is bounded by a constant times $b2^d$. For $x=2^{-2d}$ the binomial
theorem gives

$$
\binom{u+v}{v}x^v\le (1+x)^{u+v}.
$$

Taking logarithms and using $\log(1+x)\le x$ and $\log 2\le1$ bounds
the logarithm of the coefficient by
$(A+D)b(1+2d)2^{-d}$. Each $d$ occurs at most twice, so summing over the
ranges gives a constant times $b$. The squared range counts and the
small-position contribution change only the constant. Therefore
$\log|D_n|\le C\sqrt{n/\log n}$ for some $C>0$ and all sufficiently large
$n$. [Prime scales](../Erdos1163/OrderShellScales.lean) ·
[Dyadic sum](../Erdos1163/OrderShellSum.lean) ·
[Assembly](../Erdos1163/DistinctOrderUpper.lean)

## 7. The unconditional upper bound for distinct subgroup orders

The block and orbit decomposition factors a subgroup order through
primitive permutation actions. Alternating factors contribute factorials.
For the remaining factors, we bound the weighted prime exponents one
dyadic range at a time. The verified bound on the logarithm of primitive
group orders from Problem 1162 gives a budget of
$Bn(1+\lfloor\log_2 n\rfloor)^2$ for ranges with lower endpoint at most
$R\sqrt n$, for fixed constants $B$ and $R$.
[Prime-range decomposition](../Erdos1163/ShellSubgroupOrders.lean)

Above $R\sqrt n$, the budget is $Bn$. The proof uses the fixed-point bound
for prime-order elements in primitive actions of degree $d$ that omit the
alternating group. For $p^2>R^2d$, the number of fixed points is at most
$21\lfloor d/p\rfloor$. Jordan's theorem handles an element with one
nontrivial cycle. The other cases use Manning's orbit-merging argument to
construct a subgroup fixing one point. The induction applies to primitive
quotients of the supported orbits. When the supported action is transitive,
the ambient group is doubly transitive and the Sylow normalizer gives the
required fixed-point bound.
[Manning, §§1–8 and 10][manning] ·
[Fixed-point induction](../Erdos1163/LargePrimeFixedPointInduction.lean)

The valuation encoding of Section 6 applies with these range budgets.
For the upper ranges, the geometric sum bounds the cost by a constant
times $b=\sqrt{n/\log n}$. For the moderate ranges, the bound on $M_j$
and the cutoff at a constant times $\sqrt n$ give the same order of growth
even with the squared logarithmic factor in the budget. The combined
bound is $\log |D_n|\le C\sqrt{n/\log n}$ for some $C>0$ and all
sufficiently large $n$. This is `distinct_order_count_upper`.
[Moderate ranges](../Erdos1163/ModerateShellEntropy.lean) ·
[Unconditional upper bound](../Erdos1163/DistinctOrderUpperUnconditional.lean)

For the explicit bound, use a sufficiently large cutoff multiplier $R$.
Above $R\sqrt n$, the factorial degree sum is at most
$n+\lfloor n/R^2\rfloor$ and the remainder has prime weight at most
$44(n+\lfloor n/R^2\rfloor)$ on each range. These separate budgets bound
the two binomial counts individually. With
$U=4\log 2/\log n$, the prime count in range $j$ is at most $U2^j$.
For a budget bounding a list parameter by $V/2^j$, the explicit dyadic
sum bounds the total logarithmic cost by $\Gamma\sqrt{UV}$, where
$\Gamma=(3\sqrt 2/2)(8/7+5\log 2)$. Applying this to both budgets gives
a combined cost bounded by

$$
\Gamma\sqrt{4\log 2}\,(1+\sqrt{44})\sqrt{1+1/R^2}\,b.
$$

For fixed $R$, the moderate ranges cost
$O(\sqrt n(1+\log\log n)/\log n)=o(b)$. The directly recorded small
positions also cost $o(b)$. By taking $R$ sufficiently large, the
coefficient of $b$ can be any constant strictly above
$\Gamma\sqrt{4\log 2}\,(1+\sqrt{44})$. This expression is less than
125, giving `distinct_order_count_upper_explicit`. Together with
Section 5 this determines the order of growth of $\log|D_n|$.
The upper bound improves the earlier bound $\log|D_n|=O(\sqrt{n\log n})$ of Beals,
Chang, Gasarch and Torán by a factor of $\log n$.
The sharp constant of this count is not determined here.
[Beals, Chang, Gasarch and Torán][bcgt] ·
[Split budgets](../Erdos1163/SplitShellSubgroupOrders.lean) ·
[Explicit dyadic sum](../Erdos1163/ExplicitShellSum.lean) ·
[Explicit upper bound](../Erdos1163/DistinctOrderUpperExplicit.lean)

[problem]: https://www.erdosproblems.com/1163
[booklet]: https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf#page=7
[erdos-turan-ii]: https://www.renyi.hu/~p_erdos/1967-14.pdf
[sarid]: https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf
[erdos-turan]: https://www.renyi.hu/~p_erdos/1968-11.pdf
[bcgt]: https://doi.org/10.4086/cjtcs.1999.001
[maroti]: https://www.renyi.hu/~maroti/primitive.pdf
[minimum-degree]: https://arxiv.org/abs/1301.5166
[direct-products]: https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/on-minimal-faithful-permutation-representations-of-finite-groups/0C55A2C207214D2BFE4768F1D11B9EA0
[manning]: https://doi.org/10.1090/s0002-9947-1911-1500896-4
