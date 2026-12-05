module

public import Erdos1162.ThreePairEmbedding
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Isomorphism types of six-point groups on three pairs

`ThreePairSixClassification V` lists five possibilities: `V` is cyclic, embeds in `S_4`, or is
isomorphic to `S_3 × C₂`, `A_4 × C₂` or `S_4 × C₂`.
`threePairSixClassification_of_card_fibre_eq_two` shows that every transitive group of degree six
with a minimal block of two points has one of these types, using that a subgroup of `K × C₂`
projects injectively to `K` or is the product of its projection with `C₂`, and that a subgroup of
order six in `S_4` is a copy of `S_3`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv MulAction

namespace Erdos1162

private theorem natCard_threePairC2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The nontrivial element of the pair group. -/
private def pairFlip : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

private theorem threePairC2_eq_one_or_flip :
    ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = pairFlip := by
  decide

/-- A subgroup of `K × Multiplicative (ZMod 2)` either projects injectively to `K`, or is the
product of its projection with the whole pair group. -/
private theorem fst_injective_or_eq_prod_top {K : Type*} [Group K]
    (H : Subgroup (K × Multiplicative (ZMod 2))) :
    Function.Injective ((MonoidHom.fst K (Multiplicative (ZMod 2))).comp H.subtype) ∨
      H = (H.map (MonoidHom.fst K (Multiplicative (ZMod 2)))).prod ⊤ := by
  by_cases hflip : ((1 : K), pairFlip) ∈ H
  · right
    have hvert : ∀ c : Multiplicative (ZMod 2), ((1 : K), c) ∈ H := by
      intro c
      rcases threePairC2_eq_one_or_flip c with rfl | rfl
      · exact H.one_mem
      · exact hflip
    ext ⟨k, c⟩
    constructor
    · intro hkc
      exact ⟨⟨(k, c), hkc, rfl⟩, Subgroup.mem_top c⟩
    · rintro ⟨⟨⟨k', c'⟩, hk', rfl⟩, -⟩
      simpa using H.mul_mem hk' (hvert (c'⁻¹ * c))
  · left
    intro a b hab
    have hfst : ((a * b⁻¹ : H) : K × Multiplicative (ZMod 2)).1 = 1 := by
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        MonoidHom.coe_fst] at hab
      simp [hab]
    rcases threePairC2_eq_one_or_flip ((a * b⁻¹ : H) : K × Multiplicative (ZMod 2)).2 with
      hsnd | hsnd
    · exact mul_inv_eq_one.mp (Subtype.ext (Prod.ext hfst hsnd))
    · refine absurd ?_ hflip
      have hmem := (a * b⁻¹).2
      rwa [show ((a * b⁻¹ : H) : K × Multiplicative (ZMod 2)) = (1, pairFlip) from
        Prod.ext hfst hsnd] at hmem

/-- A nontrivial permutation of four points with trivial cube fixes some point. -/
private theorem exists_fixed_of_pow_three : ∀ g : Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 →
    ∃ p, g p = p := by
  decide

/-- A nontrivial permutation of four points with trivial cube fixes at most one point. -/
private theorem fixed_eq_fixed_of_pow_three : ∀ g : Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 →
    ∀ y z, g y = y → g z = z → y = z := by
  decide

private theorem card_ne_point_fin_four : ∀ p : Fin 4, Fintype.card {x : Fin 4 // x ≠ p} = 3 := by
  decide

/-- A group of six permutations of four points fixes a common point. -/
private theorem exists_common_fixed_of_card_six (J : Subgroup (Perm (Fin 4)))
    (hJ : Nat.card J = 6) : ∃ p : Fin 4, ∀ h ∈ J, h p = p := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := J) 3 (by rw [hJ]; norm_num)
  have hg3 : (g : Perm (Fin 4)) ^ 3 = 1 := by
    rw [← Subgroup.coe_pow, ← hg, pow_orderOf_eq_one, Subgroup.coe_one]
  have hg1 : (g : Perm (Fin 4)) ≠ 1 := by
    intro h
    rw [show g = 1 from Subtype.ext h, orderOf_one] at hg
    norm_num at hg
  obtain ⟨p, hp⟩ := exists_fixed_of_pow_three _ hg3 hg1
  refine ⟨p, fun h hh => ?_⟩
  have hidx : (Subgroup.zpowers g).index = 2 := by
    have hmul := (Subgroup.zpowers g).card_mul_index
    rw [Nat.card_zpowers, hg, hJ] at hmul
    omega
  have hconj : (⟨h, hh⟩ : J)⁻¹ * g * ⟨h, hh⟩ ∈ Subgroup.zpowers g := by
    simpa using (Subgroup.normal_of_index_eq_two hidx).conj_mem g (Subgroup.mem_zpowers g)
      (⟨h, hh⟩ : J)⁻¹
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
  have hkp : ((g : Perm (Fin 4)) ^ k) p = p := Perm.zpow_apply_eq_self_of_apply_eq_self hp k
  rw [show (g : Perm (Fin 4)) ^ k = h⁻¹ * g * h by simpa using congrArg Subtype.val hk] at hkp
  have hgh : (g : Perm (Fin 4)) (h p) = h p := by
    simpa [Perm.mul_apply] using congrArg h hkp
  exact fixed_eq_fixed_of_pow_three _ hg3 hg1 _ _ hgh hp

/-- Restriction of a group fixing `p` to the other three points. -/
private def restrictAway (J : Subgroup (Perm (Fin 4))) (p : Fin 4) (hp : ∀ h ∈ J, h p = p) :
    J →* Perm {x : Fin 4 // x ≠ p} where
  toFun h := (h : Perm (Fin 4)).subtypePerm fun x => by
    rw [not_iff_not]
    constructor
    · intro hx
      exact (h : Perm (Fin 4)).injective (hx.trans (hp h h.2).symm)
    · rintro rfl
      exact hp h h.2
  map_one' := by
    ext
    rfl
  map_mul' a b := by
    ext
    rfl

private theorem restrictAway_injective (J : Subgroup (Perm (Fin 4))) (p : Fin 4)
    (hp : ∀ h ∈ J, h p = p) : Function.Injective (restrictAway J p hp) := by
  intro a b hab
  refine Subtype.ext (Equiv.ext fun x => ?_)
  by_cases hx : x = p
  · subst hx
    rw [hp a a.2, hp b b.2]
  · simpa [restrictAway] using congrArg (fun σ => (σ ⟨x, hx⟩ : Fin 4)) hab

/-- Six permutations of four points form a copy of the symmetric group on three letters. -/
private theorem nonempty_mulEquiv_perm_three (J : Subgroup (Perm (Fin 4)))
    (hJ : Nat.card J = 6) : Nonempty (J ≃* Perm (Fin 3)) := by
  obtain ⟨p, hp⟩ := exists_common_fixed_of_card_six J hJ
  have hcard := card_ne_point_fin_four p
  have hbij : Function.Bijective (restrictAway J p hp) := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨restrictAway_injective J p hp, ?_⟩
    rw [hJ, Nat.card_perm, Nat.card_eq_fintype_card, hcard]
    rfl
  exact ⟨(MulEquiv.ofBijective _ hbij).trans (Fintype.equivFinOfCardEq hcard).permCongrHom⟩

/-- The possible isomorphism types of a transitive group of degree six preserving three blocks
of size two. -/
def ThreePairSixClassification (V : Subgroup (Perm (Fin 6))) : Prop :=
  IsCyclic V ∨ (∃ ι : V →* Perm (Fin 4), Function.Injective ι) ∨
    Nonempty (V ≃* Perm (Fin 3) × Multiplicative (ZMod 2)) ∨
    Nonempty (V ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∨
    Nonempty (V ≃* Perm (Fin 4) × Multiplicative (ZMod 2))

/-- A transitive group of degree six whose minimal blocks are pairs has one of the listed
isomorphism types. -/
theorem threePairSixClassification_of_card_fibre_eq_two {U : Subgroup (Perm (Fin 6))}
    [IsPretransitive U (Fin 6)] {x₀ : Fin 6} {B : Set (Fin 6)} (blk : IsMinimalBlock U x₀ B)
    (hpair : Nat.card B = 2) : ThreePairSixClassification U := by
  obtain ⟨ι, hι⟩ := blk.exists_injective_permFourProd (Nat.card_fin 6) hpair
  have hthree : 3 ∣ Nat.card U := by
    have hdvd := (stabilizer U x₀).index_dvd_card
    rw [MulAction.index_stabilizer_of_transitive U x₀, Nat.card_fin] at hdvd
    exact (show 3 ∣ 6 by norm_num).trans hdvd
  let eU : U ≃* ι.range := MonoidHom.ofInjective hι
  rcases fst_injective_or_eq_prod_top ι.range with hinj | hprod
  · exact Or.inr (Or.inl ⟨((MonoidHom.fst _ _).comp ι.range.subtype).comp eU.toMonoidHom,
      hinj.comp eU.injective⟩)
  set J := ι.range.map (MonoidHom.fst (Perm (Fin 4)) (Multiplicative (ZMod 2)))
  let eJ : U ≃* J × Multiplicative (ZMod 2) := eU.trans ((MulEquiv.subgroupCongr hprod).trans
    ((Subgroup.prodEquiv J ⊤).trans (MulEquiv.prodCongr (MulEquiv.refl J) Subgroup.topEquiv)))
  have hcardU : Nat.card U = Nat.card J * 2 := by
    rw [Nat.card_congr eJ.toEquiv, Nat.card_prod, natCard_threePairC2]
  have hJ3 : 3 ∣ Nat.card J := by
    rw [hcardU] at hthree
    exact (Nat.Coprime.dvd_mul_right (by norm_num)).mp hthree
  have hJ24 : Nat.card J ∣ 24 := by
    have := J.card_subgroup_dvd_card
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hcases : Nat.card J = 3 ∨ Nat.card J = 6 ∨ Nat.card J = 12 ∨ Nat.card J = 24 := by
    have hle := Nat.le_of_dvd (by norm_num) hJ24
    generalize Nat.card J = n at hJ3 hJ24 hle ⊢
    interval_cases n <;> omega
  rcases hcases with h | h | h | h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Or.inl (eJ.isCyclic.mpr (Group.isCyclic_prod_iff.mpr ⟨isCyclic_of_prime_card h,
      isCyclic_of_prime_card natCard_threePairC2, ?_⟩))
    rw [h, natCard_threePairC2]
    norm_num
  · obtain ⟨e⟩ := nonempty_mulEquiv_perm_three J h
    exact Or.inr (Or.inr (Or.inl ⟨eJ.trans (MulEquiv.prodCongr e (MulEquiv.refl _))⟩))
  · have hidx : J.index = 2 := by
      have := J.card_mul_index
      rw [h, Nat.card_perm, Nat.card_fin] at this
      norm_num at this
      omega
    have hA := Perm.eq_alternatingGroup_of_index_eq_two hidx
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨eJ.trans (MulEquiv.prodCongr (MulEquiv.subgroupCongr hA) (MulEquiv.refl _))⟩)))
  · have htop : J = ⊤ :=
      Subgroup.eq_top_of_card_eq J (by rw [h, Nat.card_perm, Nat.card_fin]; rfl)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eJ.trans (MulEquiv.prodCongr
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv) (MulEquiv.refl _))⟩)))

end Erdos1162
