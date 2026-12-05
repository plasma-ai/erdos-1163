module

public import Erdos1162.CenterlessEpimorphismCount
public import Erdos1162.PrimeCharacterBound
public import Erdos1162.PrimeDegreeCyclicNormalizer
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Epimorphisms onto prime-degree actions with a normal cycle

For `U ≤ S_p` with `p` prime and a normal subgroup `P` of order `p`,
`normal_prime_cycle_le_nontrivial_normal` shows that every nontrivial normal subgroup contains `P`,
and `normal_prime_cycle_quotient_card_le` gives `|U/P| ≤ p-1`. `normal_prime_cycle_epimorphisms_le`
bounds the epimorphisms from `J ≤ S_b` onto `U` by `(|Aut(U)|+1)·p^(b/p)`, paying one prime
character of the exterior or of its commutator subgroup.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

private theorem order_prime_subgroup_dichotomy {p : ℕ} (hp : p.Prime) {U : Type*} [Group U] [Finite U]
    (P : Subgroup U) (hP : Nat.card P = p) {N : Subgroup U} (hN : N ≤ P) : N = ⊥ ∨ N = P := by
  let : Fact (Nat.card P).Prime := ⟨by rwa [hP]⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card (N.subgroupOf P) with h | h
  · left
    rw [← Subgroup.map_subgroupOf_eq_of_le hN,h,Subgroup.map_bot]
  · right
    rw [← Subgroup.map_subgroupOf_eq_of_le hN,h,← MonoidHom.range_eq_map,P.range_subtype]

section LiteralAction

variable {p : ℕ} (hp : p.Prime) (U : Subgroup (Perm (Fin p)))
    (P : Subgroup U) [P.Normal] (hP : Nat.card P = p)

include hp hP in
/-- Every nontrivial normal axis of a literal prime-degree action with a
normal regular cycle contains that cycle. -/
theorem normal_prime_cycle_le_nontrivial_normal (N : Subgroup U)
    (hN : N.Normal) (hne : N ≠ ⊥) : P ≤ N := by
  let := hN
  rcases order_prime_subgroup_dichotomy hp P hP (N := N ⊓ P) inf_le_right with h | h
  · have hb : ⁅N,P⁆ = ⊥ := le_bot_iff.mp (h ▸ Subgroup.commutator_le_inf N P)
    have hc := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb
    rw [centralizer_eq_self_of_card_eq_prime hp P hP] at hc
    exact (hne ((inf_of_le_left hc).symm.trans h)).elim
  · exact h ▸ inf_le_left

include hp hP in
private theorem normal_prime_cycle_quotient_cyclic : IsCyclic (U ⧸ P) := by
  let : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.normalizer (P : Set U)
  let e : U ≃* N := ((MulEquiv.subgroupCongr P.normalizer_eq_top).trans Subgroup.topEquiv).symm
  let f : U →* MulAut P := P.normalizerMonoidHom.comp e.toMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsCyclic (ZMod (Nat.card P))ˣ := by rw [hP]; exact ZMod.isCyclic_units_prime hp
  let : IsCyclic (MulAut P) := isCyclic_of_injective (IsCyclic.mulAutMulEquiv P).toMonoidHom
    (IsCyclic.mulAutMulEquiv P).injective
  have hf : f.ker = P := by
    ext x
    change e x ∈ P.normalizerMonoidHom.ker ↔ _
    rw [Subgroup.normalizerMonoidHom_ker]
    change x ∈ Subgroup.centralizer (P : Set U) ↔ _
    rw [centralizer_eq_self_of_card_eq_prime hp P hP]
  exact isCyclic_of_injective
    ((QuotientGroup.kerLift f).comp (QuotientGroup.quotientMulEquivOfEq hf.symm).toMonoidHom)
    ((QuotientGroup.kerLift_injective f).comp (QuotientGroup.quotientMulEquivOfEq hf.symm).injective)

omit [P.Normal] in
include hp hP in
private theorem prime_cycle_center_eq_bot (hnc : ¬ IsMulCommutative U) : Subgroup.center U = ⊥ := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hc := centralizer_eq_self_of_card_eq_prime hp P hP
  have hz : Subgroup.center U ≤ P := by
    rw [← hc]
    intro z hz
    exact Subgroup.mem_centralizer_iff.mpr (fun g _ => Subgroup.mem_center_iff.mp hz g)
  rcases order_prime_subgroup_dichotomy hp P hP hz with h | h
  · exact h
  · exfalso
    have htop : P = ⊤ := by
      apply top_unique
      rw [← hc]
      intro g _
      exact Subgroup.mem_centralizer_iff.mpr (fun z hz => (Subgroup.mem_center_iff.mp (h.symm ▸ hz) g).symm)
    apply hnc
    apply IsMulCommutative.of_comm
    intro x y
    have hx : x ∈ P := htop.symm ▸ Subgroup.mem_top x
    have hy : y ∈ P := htop.symm ▸ Subgroup.mem_top y
    exact congrArg (fun z : P => z.val) (mul_comm' (⟨x,hx⟩ : P) ⟨y,hy⟩)

include hp hP in
/-- The normalizer order bounds the actual quotient by a normal prime cycle. -/
theorem normal_prime_cycle_quotient_card_le : Nat.card (U ⧸ P) ≤ p-1 := by
  have h := card_normalizer_le_of_card_eq_prime hp P hP
  rw [P.normalizer_eq_top,Subgroup.card_top, P.card_eq_card_quotient_mul_card_subgroup,hP] at h
  rw [mul_comm p (p-1)] at h
  exact Nat.le_of_mul_le_mul_right h hp.pos

include hp hP in
/-- The graphs of actual epimorphisms onto a prime-degree normal-cycle action
cost one prime character of the exterior or of its literal commutator. -/
theorem normal_prime_cycle_epimorphisms_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ (Nat.card (U ≃* U)+1)*p^(b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hc : IsMulCommutative U
  · let := hc
    have htop : P = ⊤ := by
      apply top_unique
      rw [← centralizer_eq_self_of_card_eq_prime hp P hP]
      exact fun g _ => Subgroup.mem_centralizer_iff.mpr (fun x _ => mul_comm' x g)
    have hU : Nat.card U = p := by rwa [htop,Subgroup.card_top] at hP
    let : IsCyclic U := isCyclic_of_prime_card hU
    let e : U ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq
      (by rw [hU,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    let : Finite (J →* Multiplicative (ZMod p)) :=
      Finite.of_injective (fun f : J →* Multiplicative (ZMod p) =>
        (f : J → Multiplicative (ZMod p))) DFunLike.coe_injective
    let f (g : {f : J →* U // Function.Surjective f}) := e.toMonoidHom.comp g.val
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (MonoidHom.ext fun j => e.injective (DFunLike.congr_fun h j))
    exact (Nat.card_le_card_of_injective f hf).trans ((permutation_prime_character_card_le hp J).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  · let : IsCyclic P := isCyclic_of_prime_card hP
    let : IsCyclic (U ⧸ P) := normal_prime_cycle_quotient_cyclic hp U P hP
    have hcomm : commutator U ≤ P :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
    let χ : P ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq
      (by rw [hP,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    have hc' (g : U) (hg : ∀ h : U, Commute g h) : g = 1 := by
      have hz : g ∈ Subgroup.center U := Subgroup.mem_center_iff.mpr (fun h => (hg h).eq.symm)
      rw [prime_cycle_center_eq_bot hp U P hP hc] at hz
      exact hz
    have hh := card_epimorphisms_le_commutator_characters P hcomm χ hc' (G := J)
    let C := commutator J
    let F := C.map J.subtype
    let e := C.equivMapOfInjective J.subtype J.subtype_injective
    have hf : Nat.card (C →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
      rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
      exact permutation_prime_character_card_le hp F
    rw [mul_comm] at hh
    exact hh.trans (Nat.mul_le_mul (by omega) hf)

end LiteralAction

/-- info: 'Erdos1162.normal_prime_cycle_epimorphisms_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_prime_cycle_epimorphisms_le

end Erdos1162
