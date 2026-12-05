module

public import Erdos1162.EvenPrimitivePredecessor
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.ThreePairEmbedding
import all Erdos1162.EvenPrimitivePredecessor
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Even forward row from a faithful action on five labels

`S_3 × C₂` acts faithfully on five labels (`symmetricThree_binary_faithful_five`). If `U ≤ S_6` acts
faithfully on five labels, `six_faithful_five_even_forward_row` bounds, for all large even `n`, the
family ratio of subgroups inducing `U` by `K 2^(-n/16) / n` times the sum of the total ratios in
degrees below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The three-point action and the central binary action use five disjoint labels. -/
theorem symmetricThree_binary_faithful_five :
    ∃ f : Perm (Fin 3) × Multiplicative (ZMod 2) →* Perm (Fin 5), Function.Injective f := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  let e := Finite.equivFinOfCardEq hc
  let b : Multiplicative (ZMod 2) →* Perm (Fin 2) :=
    e.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
  have hb' : Function.Injective
      (MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
    MulAction.toPerm_injective
  have hb : Function.Injective b := e.permCongrHom.injective.comp hb'
  let g := (MonoidHom.id (Perm (Fin 3))).prodMap b
  have hg : Function.Injective g := Function.Injective.prodMap Function.injective_id hb
  let f := (finSumFinEquiv (m := 3) (n := 2)).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom (Fin 3) (Fin 2)).comp g)
  exact ⟨f,(finSumFinEquiv (m := 3) (n := 2)).permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp hg)⟩

/-- A faithful comparison on five points saves one label in even degree. -/
theorem six_faithful_five_even_forward_row (U : Subgroup (Perm (Fin 6)))
    (f : U →* Perm (Fin 5)) (hf : Function.Injective f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (1*(b+1)^0)*Nat.card (OrbitQuotientMap J f.range) := by
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),pow_zero,mul_one,one_mul]
  have hrow := subgroupFamilyRatio_le_marked_predecessor_parity (D := 1) (d := 0)
    (by decide : 0 < 6) U f.range (fun _ _ => True) (fun _ _ _ => trivial) hcomp
  apply even_ambient_row_of_predecessor (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun n => familyRatio_nonneg n _) 9 64 (by norm_num)
  simpa only [Nat.add_zero,Nat.reduceAdd,Nat.cast_one,mul_one] using hrow

end Erdos1162
