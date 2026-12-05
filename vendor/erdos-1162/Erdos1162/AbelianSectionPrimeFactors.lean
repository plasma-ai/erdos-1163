module

public import Erdos1162.TransitiveConstituent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Erdos1162.TransitiveDegreeBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Prime factors of abelian sections

`Ω m = ArithmeticFunction.cardFactors m` is the number of prime factors of `m` counted with
multiplicity. A group `G` has abelian sections with at most `M` prime factors when
`Ω([L : N]) ≤ M` for every finite subgroup `L ≤ G` and every normal subgroup `N` of `L` with
`L / N` commutative. Equivalently, `Ω(|Q|) ≤ M` whenever a finite group `S` embeds into `G` and
maps onto a commutative group `Q` (`HasAbelianSectionsWithAtMostPrimeFactors.cardFactors_card_le`).

The property passes to every group embedding into `G`, and to every quotient of a finite `G`. A
permutation group of degree `n` whose orbits all have fewer than `T` points has order at most
`(T!)^n`, so it has abelian sections with at most `T! n` prime factors. Finally
`⌊√(T! n)⌋ ≤ 2 T! ⌊√(2n)⌋` for all `T` and `n`.
-/

@[expose] public section

open scoped ArithmeticFunction.Omega

namespace Erdos1162

/-- A group `G` has abelian sections with at most `M` prime factors: for every finite subgroup
`L ≤ G` and every normal subgroup `N` of `L` with `L / N` commutative, the index `[L : N]` has at
most `M` prime factors counted with multiplicity, `Ω([L : N]) ≤ M`. -/
def HasAbelianSectionsWithAtMostPrimeFactors (G : Type*) [Group G] (M : ℕ) : Prop :=
  ∀ L : Subgroup G, Finite L → ∀ (N : Subgroup L) [N.Normal], IsMulCommutative (L ⧸ N) →
    Ω N.index ≤ M

namespace HasAbelianSectionsWithAtMostPrimeFactors

variable {G : Type*} [Group G] {M : ℕ}

/-- Subgroup form: if a finite group `G` has abelian sections with at most `M` prime factors, then
`Ω([L : N]) ≤ M` for every subgroup `L ≤ G` and every normal subgroup `N` of `L` with `L / N`
commutative. -/
theorem cardFactors_index_le [Finite G] (hG : HasAbelianSectionsWithAtMostPrimeFactors G M)
    (L : Subgroup G) (N : Subgroup L) [N.Normal] (hN : IsMulCommutative (L ⧸ N)) :
    Ω N.index ≤ M :=
  hG L inferInstance N hN

/-- Homomorphism form: if `G` has abelian sections with at most `M` prime factors, a finite group
`S` embeds into `G` by `ι`, and `π` maps `S` onto a commutative group `Q`, then `Ω(|Q|) ≤ M`. -/
theorem cardFactors_card_le (hG : HasAbelianSectionsWithAtMostPrimeFactors G M) {S Q : Type*}
    [Group S] [Finite S] [Group Q] [IsMulCommutative Q] {ι : S →* G} (hι : Function.Injective ι)
    {π : S →* Q} (hπ : Function.Surjective π) : Ω (Nat.card Q) ≤ M := by
  let e : S ≃* ι.range := MonoidHom.ofInjective hι
  let φ : ι.range →* Q := π.comp e.symm.toMonoidHom
  have hφ : Function.Surjective φ := hπ.comp e.symm.surjective
  have hcomm : IsMulCommutative (ι.range ⧸ φ.ker) := by
    let f := QuotientGroup.quotientKerEquivOfSurjective φ hφ
    exact ⟨⟨fun a b => f.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have h := hG ι.range (Finite.of_equiv S e.toEquiv) φ.ker hcomm
  rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top] at h

/-- If `G` has abelian sections with at most `M` prime factors and `e : K → G` is an injective
homomorphism, then `K` has abelian sections with at most `M` prime factors. -/
theorem of_injective {K : Type*} [Group K] (hG : HasAbelianSectionsWithAtMostPrimeFactors G M)
    {e : K →* G} (he : Function.Injective e) : HasAbelianSectionsWithAtMostPrimeFactors K M := by
  intro L _ N _ hN
  rw [Subgroup.index_eq_card]
  exact hG.cardFactors_card_le (ι := e.comp L.subtype) (he.comp L.subtype_injective)
    (QuotientGroup.mk'_surjective N)

/-- If a finite group `G` has abelian sections with at most `M` prime factors and `q : G → K` is a
surjective homomorphism, then `K` has abelian sections with at most `M` prime factors. -/
theorem of_surjective [Finite G] {K : Type*} [Group K]
    (hG : HasAbelianSectionsWithAtMostPrimeFactors G M) {q : G →* K}
    (hq : Function.Surjective q) : HasAbelianSectionsWithAtMostPrimeFactors K M := by
  intro L _ N _ hN
  rw [Subgroup.index_eq_card]
  exact hG.cardFactors_card_le (ι := (L.comap q).subtype) (L.comap q).subtype_injective
    (π := (QuotientGroup.mk' N).comp (q.subgroupComap L))
    ((QuotientGroup.mk'_surjective N).comp (q.subgroupComap_surjective L hq))

end HasAbelianSectionsWithAtMostPrimeFactors

section Cutoff

variable {n T : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

/-- Under the orbit cutoff for `(T, H)`, the permutation group `H ≤ S_n` has order at most
`(T!)^n`. -/
theorem card_le_factorial_pow_of_hasOrbitCutoff (hT : HasOrbitCutoff T H) :
    Nat.card H ≤ T.factorial ^ n := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient H (Fin n))
  calc Nat.card H
      ≤ Nat.card (∀ O : MulAction.orbitRel.Quotient H (Fin n), transitiveConstituent H O) :=
        Nat.card_le_card_of_injective _ simultaneousRestriction_injective
    _ = ∏ O, Nat.card (transitiveConstituent H O) := Nat.card_pi
    _ ≤ T.factorial ^ Finset.univ.card :=
        Finset.prod_le_pow_card _ _ _ fun O _ => card_transitiveConstituent_le_factorial hT O
    _ ≤ T.factorial ^ n := by
        refine Nat.pow_le_pow_right T.factorial_pos ?_
        rw [Finset.card_univ, Fintype.card_eq_nat_card]
        exact card_orbitRel_quotient_le

/-- Under the orbit cutoff for `(T, H)`, the permutation group `H ≤ S_n` has abelian sections with
at most `T! n` prime factors. -/
theorem hasAbelianSectionsWithAtMostPrimeFactors_of_hasOrbitCutoff (hT : HasOrbitCutoff T H) :
    HasAbelianSectionsWithAtMostPrimeFactors H (T.factorial * n) := by
  intro L _ N _ _
  have hle : N.index ≤ T.factorial ^ n :=
    (Nat.le_of_dvd Nat.card_pos N.index_dvd_card).trans
      ((Subgroup.card_le_card_group L).trans (card_le_factorial_pow_of_hasOrbitCutoff hT))
  have htwo : T.factorial ^ n ≤ 2 ^ (T.factorial * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  calc Ω N.index = N.index.primeFactorsList.length := ArithmeticFunction.cardFactors_apply
    _ ≤ Nat.log 2 N.index := primeFactors_length_le_log Subgroup.index_ne_zero_of_finite
    _ ≤ Nat.log 2 (2 ^ (T.factorial * n)) := Nat.log_mono_right (hle.trans htwo)
    _ = T.factorial * n := Nat.log_pow (by norm_num) _

end Cutoff

/-- For all natural numbers `T` and `n`, `⌊√(T! n)⌋ ≤ 2 T! ⌊√(2n)⌋`. -/
theorem sqrt_factorial_mul_le (T n : ℕ) :
    Nat.sqrt (T.factorial * n) ≤ 2 * T.factorial * Nat.sqrt (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set r := Nat.sqrt (2 * n)
  have hr : 0 < r := Nat.sqrt_pos.mpr (by omega)
  have hsq : 2 * n < (r + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * n)
  have hf := T.factorial_pos
  have hn' : n ≤ 2 * r ^ 2 := by nlinarith
  have hle : T.factorial * n ≤ (2 * T.factorial * r) ^ 2 := by
    calc T.factorial * n ≤ T.factorial * (2 * r ^ 2) := Nat.mul_le_mul_left _ hn'
      _ ≤ (2 * T.factorial * r) ^ 2 := by nlinarith
  calc Nat.sqrt (T.factorial * n) ≤ Nat.sqrt ((2 * T.factorial * r) ^ 2) := Nat.sqrt_le_sqrt hle
    _ = 2 * T.factorial * r := Nat.sqrt_eq' _

end Erdos1162
