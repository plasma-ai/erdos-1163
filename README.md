# Erdős Problem 1163: the law of uniform subgroup orders

This Lean 4 project concerns [Erdős Problem 1163](https://www.erdosproblems.com/1163), as cataloged by Thomas F. Bloom. It proves a complete asymptotic law for the order of a uniformly chosen subgroup of the labelled symmetric group `S_n`, which answers the problem under uniform subgroup sampling. Each actual subgroup has the same probability, and conjugate subgroups count separately. Lean proves that an explicit finite model approximates the probabilities of all arithmetic events simultaneously, with total-variation error tending to zero. The Lean limits have no rates and concern this sampling rule.

Erdős and Turán asked “Describe (by statistical means) the arithmetic structure of the orders of subgroups of `S_n`.” The 1999 booklet *Some of Paul's favorite problems* places this question, 5.74, next to 5.73, which asks for a count of all subgroups and a statistical theorem on their orders. In their 1967 paper II, Erdős and Turán used “arithmetical structure” for statements about prime factors of the orders of almost all permutations. Together these sources support the uniform-subgroup reading. [Erdős Problems](https://www.erdosproblems.com/1163) · [Plasma AI's wiki](https://erdosproblems.ai/wiki/problems/group_theory/E1163) · [1999 booklet, Problems 5.73–5.74](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf#page=7) · [Erdős and Turán, II](https://www.renyi.hu/~p_erdos/1967-14.pdf)

Write `H_n` for the sampled subgroup. Lean proves

```
Pr(|H_n| = 2^k for some k) → 1,       Pr(the prime factors of |H_n| are {2}) → 1        for even n,
Pr(|H_n| = 3 · 2^k for some k) → 1,   Pr(the prime factors of |H_n| are {2, 3}) → 1     for odd n,
(v₂(|H_n|) − μ_n) / σ_n → N(0, 1) in distribution,
sup_A |Pr(|H_n| ∈ A) − Q_n(A)| → 0.
```

Here `v₂(|H_n|)` is the exponent of two in the order, and the supremum runs over all sets `A` of natural numbers. The center `μ_n` is asymptotic to `3n/8`, the scale `σ_n` is explicit, and `Q_n` is an explicit finite configuration law. The argument below defines all three.

For the related reading that asks about the set `D_n` of distinct attainable orders, the project bounds the size of that set: `log |D_n|` has order `√(n/log n)`, with lower constant `(log 2)²/4 > 0.12` and upper constant 125 for all sufficiently large `n`. The answer above does not use these bounds, and the sharp constant of this count is not determined here. The lower bound and the explicit upper bound are in `Erdos1163/FinalAssembly.lean` and `Erdos1163/DistinctOrderUpperExplicit.lean`.

Dixon proved in 1969 that two independent uniform permutations generate `A_n` or `S_n` with probability tending to one. For any fixed number `k ≥ 2` of independent uniform permutations, the generated subgroup therefore has order `n!/2` or `n!` with limiting probabilities `2^(−k)` and `1 − 2^(−k)`. [Dixon](https://link.springer.com/article/10.1007/BF01110210)

Plasma AI derived the order laws from the vendored results and proved the distinct-order upper bounds with AI agents using the models GPT-6.2 Sol, Qwen4 Max, and Claude Opus 5.5, and wrote the Lean formalization with AI agents. The order laws rest on Sarid's subgroup count, and the distinct-order lower bound uses the prime-cycle construction of Beals, Chang, Gasarch and Torán, as credited below. Plasma AI has reviewed the proof internally. The [blueprint](blueprint/proof.md) gives the argument in prose, and `formalization.yaml` records the models and tools used in each phase.

This formalization has been [registered in Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000046).

## The argument

The counting asymptotic from Erdős Problem 1162 shows that the number of subgroups is asymptotic to the number of labelled configurations. All but a vanishing fraction of configurations embed injectively into the subgroups, preserving order. For every `ε > 0`, in all sufficiently large degrees, `|Pr(|H_n| ∈ A) − Q_n(A)| < ε` for every set `A` of natural numbers, where `Q_n` is the configuration law in degree `n`. The order distribution is in `Erdos1163/OrderDistribution.lean`.

The configuration model uses the orbit types `C₂` on two points, the Klein four-group and the dihedral group of order eight on four points, and an extraspecial group of order 32 on eight points. In odd degree the remaining part is either a fixed point or an `S₃` action on three points. Put `R = ⌊n/2⌋`. For the order law `Q_n`, fix any `r > 0` and take independent Poisson variables `a, v, b, e` with means `r/2, r²/24, r²/8, r⁴/384`, respectively. Use a marker `s = 0` in even degree and an independent Bernoulli marker with odds `r/6` in odd degree. Condition on `a + 2(v + b) + 4e + s = R` and independently choose a uniform subspace of the binary vector space of dimension `R`. If its dimension is `j`, the model order is `2^(j+b+e) · 3^s`. The explicit law `Q_n` and its identification with the configuration law are in `Erdos1163/PalomarOrderModel.lean`.

The odd-degree marker has probability tending to one after conditioning. On the resulting high-probability parity event, `log₂ |H_n| − v₂(|H_n|)` is either zero or `log₂ 3`. For `n ≥ 2` let `r > 0` solve `R = r/2 + r²/3 + r⁴/96`, and set `μ_n = 3R/4 + r²/24 − r/8` and `σ_n = r/√24`. The scale `σ_n` grows without bound, so the Gaussian limit for `log₂ |H_n|` from Problem 1162 transfers to `(v₂(|H_n|) − μ_n) / σ_n`. The prime-factor proof uses concentration of `log₂ |H_n| / n` near `3/8` to exclude the orders 1 and 3 with probability tending to one. The parity, exponent and prime-factor proofs are in `Erdos1163/Model.lean`, `Erdos1163/Exponent.lean` and `Erdos1163/PrimeFactors.lean`.

For the distinct-order lower bound, choose a set of distinct primes with sum at most `n`. Each subset gives a cyclic subgroup generated by a permutation with one disjoint cycle of each chosen prime length. Unique factorization makes the orders distinct. Chebyshev's prime-counting estimate gives enough primes to obtain the stated constant. The cycle construction and the prime budget are in `Erdos1163/CycleOrders.lean` and `Erdos1163/PrimeBudget.lean`.

For the conditional upper bound, assume a single natural number `B` such that for every `n` and every `m ∈ D_n` there are `R > 0` and integers `d_i ≥ 2` satisfying

```
m = R ∏_i (d_i!/2),     ∑_i d_i ≤ Bn,     ∑_{p prime} (p − 1) v_p(R) ≤ Bn.
```

Each order is determined by its prime exponents. We record the exponents at small primes directly and count the lists on the remaining dyadic prime ranges. On each range, the factorial contribution is a weakly decreasing list with bounded entries and the remainder has bounded sum. Chebyshev's upper estimate and the binomial theorem give a summable bound for the logarithms of the range counts. This proves `log |D_n| ≤ C √(n/log n)` for some `C > 0` and all sufficiently large `n`. The valuation encoding, the prime ranges, the dyadic sum and the conditional upper bound are in `Erdos1163/OrderShellEncoding.lean`, `Erdos1163/OrderShellScales.lean`, `Erdos1163/OrderShellSum.lean` and `Erdos1163/DistinctOrderUpper.lean`.

Lean derives the decomposition from a linear prime-weight bound on primitive permutation groups omitting the natural alternating group. The proof uses the minimal-block and orbit machinery from Problem 1162 to factor orders through primitive actions. If the primitive weight is at most `C d` in degree `d`, one common decomposition budget is `B = 2C + 24`. The primitive reduction is in `Erdos1163/SubgroupOrderDecomposition.lean`.

Lean also reduces the upper bound to prime weights and proper subgroup indices of finite simple groups. The affine primitive case has weight at most three times its degree. The proof retains alternating socle factors as exact factorials and verifies their degree and outer automorphism budgets. This reduction leaves the corresponding estimates for nonalternating finite simple groups as its hypothesis. The affine bound and the simple group reduction are in `Erdos1163/AffinePrimeWeight.lean` and `Erdos1163/SimpleOrderBoundAlternating.lean`. The compared theorems use the separate prime-range argument below.

The unconditional upper bounds use a separate budget for each prime range. For sufficiently large primes, Lean proves the required fixed-point estimate by induction on the permutation degree. The proof uses Jordan's theorem for the single-cycle case, Manning's orbit-merging argument to construct supported subgroups, and the Sylow normalizer on fixed points in the doubly transitive case. The moderate prime ranges use the primitive order bound from Problem 1162. The explicit bound tracks the factorial and remainder budgets separately across the large prime ranges. The fixed-point estimate, the counting proof and the explicit estimate are in `Erdos1163/LargePrimeFixedPointInduction.lean`, `Erdos1163/DistinctOrderUpperShells.lean` and `Erdos1163/DistinctOrderUpperExplicit.lean`.

## Literature and scope

The order laws rest on Amir Sarid's critical family and relative counting theorem. The vendored Erdős Problem 1162 counting proof follows Sarid's mathematics and, in places, the statements and names of lemmas in his Lean formalization. The order laws also use the Gaussian log-order theorem that Plasma AI proved in the Erdős Problem 1162 formalization. [Sarid's manuscript](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf)

Max Marquardt's working notes for Problem 1162 predict the parity dichotomy under unproved typicality premises. A uniform subgroup is a 2-group with probability tending to one in even degree. In odd degree, the family with a three-point `S₃` orbit dominates by a factor of about `r/6`. For the even-degree family, the notes also predict the centering correction `r²/24 − r/8` and scale `n^(1/4)` by a Gaussian heuristic. [Marquardt, §9.6](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L444-L460) · [Marquardt, §9.7](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L462-L473)

On Bloom's site, ebarschkis proposed the uniform-subgroup reading on March 1, 2026. Przemek Chojecki listed it alongside the divisor-set and random-generation readings on April 29, 2026. In a partial proof claim posted on September 4, 2026, tienxion credits GPT-6 and gives the estimate that the base-two logarithm of the number of subgroups of order `2^j` is `n²/16 + O(n log n)` uniformly for `⌊n/4⌋ ≤ j ≤ ⌊n/2⌋`. The uniform subgroup order law remains open in that claim. [Discussion](https://www.erdosproblems.com/forum/discuss/1163) · [Proof claims](https://www.erdosproblems.com/forum/thread/1163/proof-claims)

Colva M. Roney-Dougal and Gareth Tracey study random subgroups under the same uniform sampling rule. In Theorem 1 they bound the base-two logarithm of the subgroup count between `n²/16 + α n log₂ n` and `n²/16 + β n^(3/2)` for positive constants `α` and `β`. Sarid sharpened this asymptotic. Theorem 4 bounds the probability of nilpotence away from one for `n ≡ 3 (mod 4)`. Theorem 5 shows that a uniform nilpotent subgroup is a 2-group with probability tending to one. Theorem 6 gives, with probability tending to one, a Sylow 2-subgroup of order at least `2^(νn)` for `ν < 1/2 − √3/4` and an elementary abelian 2-section of order at least `2^(ηn)` for `η < 1/16`. [Roney-Dougal and Tracey](https://arxiv.org/abs/2503.05416)

Erdős and Turán's *On some problems of a statistical group-theory. IV* (1968, Theorem I) proves that the number of distinct element orders has logarithm asymptotic to `(2π/√6) √(n/log n)`. Element orders are orders of cyclic subgroups, so their theorem gives a stronger lower bound for `D_n`. [Erdős and Turán](https://www.renyi.hu/~p_erdos/1968-11.pdf)

Beals, Chang, Gasarch and Torán encode the order of every subgroup of `S_n` in `O(√(n log n))` bits, so `log |D_n| = O(√(n log n))`. The upper bounds here improve this by a factor of `log n`. They also remark that disjoint cycles of prime lengths give `log |D_n| = Ω(√(n/log n))`, the construction used for the lower bound here. [Beals, Chang, Gasarch and Torán](https://doi.org/10.4086/cjtcs.1999.001)

Manning's *On the limit of the degree of primitive groups* (1911, §§1–8) shows, under stated side conditions, that a prime-order generator joining two orbits of a subgroup while adding as few new points as possible has at most one new point in each cycle. Section 10 applies this orbit-merging argument to primitive groups. The large-prime fixed-point estimate here adapts it to elements of prime order `p > 2` with `q < p` nontrivial cycles. When such an element fixes a point, merging gives a subgroup fixing exactly one point. Merging also gives transitive supports of size at most `pq + q²`, which force double transitivity in primitive actions of larger degree. [Manning](https://doi.org/10.1090/s0002-9947-1911-1500896-4)

## Publication layout

`Challenge.lean` states four uniform order laws and three bounds on the number of distinct subgroup orders using only Mathlib imports. Its seven `sorry` proofs are deliberate: this file contains the statements to audit. `Solution.lean` imports the proof development and supplies the seven theorems. `comparator.json` selects their names and the allowed axioms, only `propext`, `Quot.sound` and `Classical.choice`, for [Comparator](https://github.com/leanprover/comparator). `Erdos1163/PalomarOrderModel.lean` connects the explicit probabilities in the challenge to the labelled configuration theorem in `Erdos1163/OrderDistribution.lean`.

The proof development lives under `Erdos1163/`:

- `Erdos1163/Statement.lean` defines subgroup sampling, the exponent center, and the distinct-order count used in the challenge. `Erdos1163/PalomarOrderModel.lean` defines the challenge's explicit order probability model.
- `Erdos1163/Model.lean` and `Erdos1163/Transfer.lean` prove the parity law for configurations and transfer it to subgroups.
- `Erdos1163/Exponent.lean` transfers the Gaussian law to the 2-adic exponent. `Erdos1163/OrderAtoms.lean` and `Erdos1163/OrderDistribution.lean` give the model masses and the total-variation limit.
- `Erdos1163/FinalAssembly.lean` assembles the parity law, Gaussian exponent law, and distinct-order lower bound.
- `Erdos1163/PrimeFactors.lean` proves the limit for the set of prime factors.
- `Erdos1163/DistinctOrderUpper.lean` assembles the conditional upper bound from the finite valuation count and dyadic estimates.
- `Erdos1163/DistinctOrderUpperUnconditional.lean` proves the unconditional upper bound and combines it with the explicit lower bound.
- `Erdos1163/DistinctOrderUpperExplicit.lean` proves that the upper constant 125 suffices.

One vendored library lives under `vendor/`, in its own directory with its upstream license (Apache 2.0) and a provenance README:

- `vendor/erdos-1162/` holds the import closure of the `Erdos1162` modules this project imports, 1,114 modules from Plasma AI's [Erdős Problem 1162 formalization](https://github.com/plasma-ai/erdos-1162/tree/06da04c85f98077d6ae3e5393f5b7a9915169efa) under their upstream module names. They supply the subgroup count, the labelled configuration model, the log-order limits and the primitive order bound. Its license is `vendor/erdos-1162/LICENSE`, and `vendor/erdos-1162/README.md` records the provenance.

Every Lean file uses the module system and begins with `module`. The project files expose their definitions with `@[expose] public section`, except eight that open a plain `public section`. They use `public import` for re-exports, and 58 of them also use plain `import` for private imports. The vendored files keep their upstream imports and sections. No file imports all of Mathlib. The project and blueprint are licensed under Apache 2.0 (`LICENSE`).

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/StatementCheck.lean` expands the uniform sampling probabilities and restates the distinct-order bounds using the raw set of subgroup orders. Run it on a built library with `lake env lean scripts/StatementCheck.lean`. `scripts/` also holds the checks of the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate), unchanged: `check-lean-sources.py` checks the module headers and the 10,000-line limit, `validate-formalization.rb` checks `formalization.yaml`, and `verify-comparator.sh` runs the toolchain's `lake comparator` with its bundled NanoDa and con-ron kernels (it needs Linux and `bwrap`). Palomar registers only NanoDa with `lake comparator` and replays con-ron afterwards as a separate, advisory check.

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its intentional `sorry` warnings. The proofs in `Solution` can also be built directly with `lake build Solution`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-1163,
  author = {{Plasma AI}},
  title = {{Erdős Problem 1163: the law of uniform subgroup orders}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-1163}},
  year = {2026}
}
```
