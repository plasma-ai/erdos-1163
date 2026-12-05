module

public import Erdos1162.QuartetThreeBlockCore
public import Erdos1162.QuartetTranslationDual
public import Erdos1162.ElementaryWreathCharacterChart
public import Erdos1162.CyclicMonomialCapacity
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Ternary sign chart of quartet actions

For `L ≤ S₃` with `3 ∣ |L|`, `quartetTernaryKernelEquiv` identifies its sign kernel with the
additive group of `ZMod 3`, with conjugation acting by multiplication by the sign. For a transitive
group with a minimal four-point block, `quartetSignWreath` embeds the sign quotient in a wreath
product. When the block has three translates, `threeQuartetSignPermutation_injective` gives a
faithful action on six labels and `three_quartet_ternary_ambient_dual_uniform` shows that each
ternary coordinate-dual subrepresentation is cyclic.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- The genuine sign quotient acts on a ternary translation coordinate by
multiplication by its sign. -/
def quartetTernaryScalar : ℤˣ →* (ZMod 3)ˣ := Units.map (Int.castRingHom (ZMod 3)).toMonoidHom

def quartetTernaryRepresentation : Representation (ZMod 3) ℤˣ (ZMod 3) where
  toFun u := LinearMap.lsmul (ZMod 3) (ZMod 3) (quartetTernaryScalar u).val
  map_one' := by
    apply LinearMap.ext
    intro x
    change (quartetTernaryScalar 1).val*x = x
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    change (quartetTernaryScalar (a*b)).val * x =
      (quartetTernaryScalar a).val * ((quartetTernaryScalar b).val*x)
    simp only [map_mul, Units.val_mul, mul_assoc]

@[simp] theorem quartetTernaryRepresentation_apply (u : ℤˣ) (x : ZMod 3) :
    quartetTernaryRepresentation u x = (quartetTernaryScalar u).val*x := rfl

private theorem ternary_conj_by_sign : ∀ g k : Perm (Fin 3), Perm.sign k = 1 →
    g*k*g⁻¹ = if Perm.sign g = 1 then k else k⁻¹ := by decide

/-- The actual sign kernel of a local pairing component is a ternary line. -/
noncomputable def quartetTernaryKernelEquiv (L : Subgroup (Perm (Fin 3)))
    (hL : 3 ∣ Nat.card L) : (Perm.sign.comp L.subtype).ker ≃* Multiplicative (ZMod 3) := by
  let := isCyclic_of_prime_card (quartet_pairing_sign_kernel_card_three L hL)
  apply mulEquivOfCyclicCardEq
  rw [quartet_pairing_sign_kernel_card_three L hL, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The group chart of the actual ternary line intertwines conjugation
with its sign action. -/
theorem quartetTernaryKernelEquiv_conj (L : Subgroup (Perm (Fin 3))) (hL : 3 ∣ Nat.card L)
    (g : L) (k : (Perm.sign.comp L.subtype).ker) :
    (quartetTernaryKernelEquiv L hL (MulAut.conjNormal g k)).toAdd =
      quartetTernaryRepresentation (Perm.sign g.val) (quartetTernaryKernelEquiv L hL k).toAdd := by
  have h := ternary_conj_by_sign g.val k.val.val k.property
  let e := quartetTernaryKernelEquiv L hL
  rcases Int.units_eq_one_or (Perm.sign g.val) with hg | hg
  · have hk : MulAut.conjNormal g k = k := by
      apply Subtype.ext
      apply Subtype.ext
      change g.val*k.val.val*g.val⁻¹ = k.val.val
      simpa only [hg, ite_true] using h
    rw [hk, hg, map_one]
    rfl
  · have hne : Perm.sign g.val ≠ 1 := hg.trans_ne (by decide)
    have hk : MulAut.conjNormal g k = k⁻¹ := by
      apply Subtype.ext
      apply Subtype.ext
      change g.val*k.val.val*g.val⁻¹ = k.val.val⁻¹
      simpa only [ite_eq_right hne] using h
    rw [hk, hg, map_inv, quartetTernaryRepresentation_apply]
    change -(e k).toAdd = (-1 : ZMod 3)*(e k).toAdd
    rw [neg_one_mul]

private theorem ternary_order_three_cycle : ∀ g : Perm (Fin 3), g^3 = 1 → g ≠ 1 →
    ∀ i : Fin 3, ∃ n : Fin 3, (g^(n:ℕ)) 0 = i := by decide

/-- A transitive group of permutations of three points has an element whose
powers carry one point to every point. -/
private theorem exists_cycle_of_card_three {X : Type} [Finite X] (J : Subgroup (Perm X))
    [IsPretransitive J X] (hs : Nat.card X = 3) (e : X ≃ Fin 3) :
    ∃ q : J, ∀ i : X, ∃ n : ℕ, ((q.val)^n) (e.symm 0) = i := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdiv : 3 ∣ Nat.card J := by
    have h := (stabilizer J (e.symm 0)).card_eq_card_quotient_mul_card_subgroup
    rw [← Subgroup.index, index_stabilizer_of_transitive J (e.symm 0), hs] at h
    exact ⟨_,h⟩
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' 3 hdiv
  have hq3 : q^3 = 1 := (orderOf_eq_prime_iff.mp hq).1
  have hqne : q ≠ 1 := (orderOf_eq_prime_iff.mp hq).2
  let f := e.permCongrHom.toMonoidHom.comp J.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hp3 : (f q)^3 = 1 := by rw [← map_pow,hq3,map_one]
  have hpne : f q ≠ 1 := fun h => hqne (hf (h.trans (map_one _).symm))
  refine ⟨q,fun i => ?_⟩
  obtain ⟨n,hn⟩ := ternary_order_three_cycle (f q) hp3 hpne (e i)
  refine ⟨n.val,e.injective ?_⟩
  rw [← map_pow] at hn
  exact hn

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- The sign-compressed wreath quotient after removing the ternary kernel. -/
noncomputable abbrev quartetSignWreath := QuotientGroup.kerLift ((WreathProduct.map
  (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
    (quartetPairingWreath U hB hsize))

/-- Relabel the two sign labels over each of the three actual blocks. -/
noncomputable def threeQuartetSignLabels (hs : Nat.card (blockSystem U B) = 3) :
    ℤˣ × blockSystem U B ≃ Fin 6 :=
  Finite.equivFinOfCardEq (by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, hs])

/-- Retaining the sign coordinate gives a literal six-label quotient of a
three-quartet action. -/
noncomputable def threeQuartetSignPermutation (hs : Nat.card (blockSystem U B) = 3) :
    ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin 6) :=
  (threeQuartetSignLabels U hs).permCongrHom.toMonoidHom.comp
    ((WreathProduct.toPerm ℤˣ (inducedGroup U (blockSystem U B)) (blockSystem U B) ℤˣ).comp
      (quartetSignWreath U hB hsize))

theorem threeQuartetSignPermutation_injective (hs : Nat.card (blockSystem U B) = 3) :
    Function.Injective (threeQuartetSignPermutation U hB hsize hs) :=
  (threeQuartetSignLabels U hs).permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (QuotientGroup.kerLift_injective _))

/-- On three blocks the ambient ternary coordinate dual is cyclic on every
invariant subspace under the actual sign-compressed action. -/
theorem three_quartet_ternary_ambient_dual_uniform (hs : Nat.card (blockSystem U B) = 3) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual 1 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let ρ := quartetSignWreath U hB hsize
  let Q := inducedGroup U (blockSystem U B)
  let top := Q.subtype.comp (wreathTopHom ρ)
  let J := top.range
  let : IsPretransitive J (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    refine ⟨top.rangeRestrict (QuotientGroup.mk' _ a),?_⟩
    exact ha⟩
  let e : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hs
  -- Eliminate in term mode: `obtain` is slow against a goal that mentions the domain of `ρ`.
  exact (exists_cycle_of_card_three J hs e).elim fun q hcycle =>
    (MonoidHom.mem_range.mp q.property).elim fun g hg =>
      (cyclic_wreath_scalar_uniform ρ quartetTernaryRepresentation g (e.symm 0) fun i =>
        (hcycle i).imp fun n hn => by
          have he : (top g)^n = Q.subtype (((ρ g).right)^n) := (map_pow Q.subtype _ _).symm
          rw [← hg, he] at hn
          exact hn).2

/-- info: 'Erdos1162.three_quartet_ternary_ambient_dual_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_quartet_ternary_ambient_dual_uniform

end Erdos1162
