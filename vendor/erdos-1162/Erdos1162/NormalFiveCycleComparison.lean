module

public import Erdos1162.NormalPrimeCycleCharacters
public import Erdos1162.NaturalFourQuotientCount
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Quotient comparison for five-point actions with a normal 5-cycle

For `U ≤ S₅` with a normal subgroup `P` of order five and any `v ≥ |U/P|`,
`normal_cycle_five_quotient_comparison` finds `V ≤ S_v` isomorphic to `U/P`, transitive when
`v = |U/P|`, such that the quotient maps from any `J ≤ S_b` to `U` number at most
`(|Aut(U)|+1)·5^⌊b/5⌋` plus those to `V`. Every nontrivial normal subgroup of `U` contains `P`, so
each proper quotient factors through `U/P`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- Proper quotient axes of a literal five-point action factor through its
normal regular cycle. The regular quotient action retains its own entire
orbit when the number of comparator labels equals the quotient order. -/
theorem normal_cycle_five_quotient_comparison
    (U : Subgroup (Perm (Fin 5))) (P : Subgroup U) [P.Normal]
    (hP : Nat.card P = 5) {v : ℕ} (hv : Nat.card (U ⧸ P) ≤ v) :
    ∃ V : Subgroup (Perm (Fin v)), Nonempty ((U ⧸ P) ≃* V) ∧
      (Nat.card (U ⧸ P) = v → IsPretransitive V (Fin v)) ∧
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤
          (Nat.card (U ≃* U)+1)*5^(b/5) + Nat.card (OrbitQuotientMap J V) := by
  classical
  let Q := U ⧸ P
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ↪ Fin v := (Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin,← Nat.card_eq_fintype_card])).some
  let f := (Perm.viaEmbeddingHom e).comp (toPermHom Q Q)
  have hf : Function.Injective f :=
    (Perm.viaEmbeddingHom_injective e).comp toPerm_injective
  refine ⟨f.range,⟨MonoidHom.ofInjective hf⟩,?_,fun b J => ?_⟩
  · intro h
    have he : Function.Surjective e := (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective,by simpa only [Nat.card_fin,← Nat.card_eq_fintype_card] using h⟩ |>.surjective
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := he x
    obtain ⟨b,rfl⟩ := he y
    refine ⟨f.rangeRestrict (b*a⁻¹),?_⟩
    change f (b*a⁻¹) (e a) = e b
    rw [MonoidHom.comp_apply,Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]
    congr 1
    change b*a⁻¹*a = b
    simp [mul_assoc]
  · let π := QuotientGroup.mk' P
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
    have hp : Nat.Prime 5 := by decide
    have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
      rw [QuotientGroup.ker_mk' P]
      exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
    have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hsplit
    apply hsplit.trans
    rw [add_comm (Nat.card (OrbitQuotientMap J f.range))]
    exact Nat.add_le_add_right (normal_prime_cycle_epimorphisms_le hp U P hP J) _

/-- info: 'Erdos1162.normal_cycle_five_quotient_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_cycle_five_quotient_comparison

end Erdos1162
