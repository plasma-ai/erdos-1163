module

public import Erdos1162.CyclicFourPacketSupports
public import Erdos1162.CyclicOrbitDeletion
import all Erdos1162.BinaryDegreeFourPriority

/-!
# Regular cyclic four-point supports from cyclic orbits

A cyclic transitive local action on four labels gives a regular cyclic chart on the same support
(`regularCyclicFourSupport_of_local_action`). If a permutation group of degree `n` has a cyclic
transitive four-point orbit and has no large cyclic four-packet, then its number of regular cyclic
four-point supports is positive and strictly less than `64 (⌊log₂ n⌋ + 1)`
(`regularCyclicFourSupports_count_residual`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- A cyclic transitive four-point action gives an actual regular cyclic
chart on the same labelled support. -/
theorem regularCyclicFourSupport_of_local_action {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin 4))} [IsPretransitive U (Fin 4)] [IsCyclic U]
    {u : Fin 4 ↪ Fin n} (hu : InducesLocalAction H u U) :
    IsRegularCyclicFourSupport H (Set.range u) := by
  classical
  let : CommGroup U := IsCyclic.commGroup
  have hCard := BinaryNormalF.degreeFour_card_eq_four_of_commutative U
  let e : MulZMod4 ≃* U := mulEquivOfCyclicCardEq (natCard_mulZMod4.trans hCard.symm)
  let v (g : U) : Fin 4 := g.val 0
  have hv : Function.Surjective v := fun j => MulAction.exists_smul_eq U 0 j
  let : Fintype U := Fintype.ofFinite U
  have hCards : Fintype.card U = Fintype.card (Fin 4) := by
    rw [← Nat.card_eq_fintype_card,hCard,Fintype.card_fin]
  let j : U ≃ Fin 4 := Equiv.ofBijective v
    ((Fintype.bijective_iff_surjective_and_card v).2 ⟨hv,hCards⟩)
  let w := (e.toEquiv.trans j).toEmbedding.trans u
  refine ⟨w,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨j (e z),rfl⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨z,hz⟩ := (e.toEquiv.trans j).surjective i
      exact ⟨z,congrArg u hz⟩
  · intro g hg
    obtain ⟨l,hl⟩ := hu.1 g hg
    refine ⟨e.symm l,fun z => ?_⟩
    change g (u ((e z).val 0)) = u ((e (e.symm l * z)).val 0)
    rw [map_mul,e.apply_symm_apply]
    exact hl ((e z).val 0)
  · intro t
    obtain ⟨g,hg,hl⟩ := hu.2 (e t)
    refine ⟨g,hg,fun z => ?_⟩
    change g (u ((e z).val 0)) = u ((e (t*z)).val 0)
    rw [map_mul]
    exact hl ((e z).val 0)

theorem exists_regularCyclicFourSupport_of_hasCyclicTransitiveOrbit {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : HasCyclicTransitiveOrbit 4 H) :
    ∃ S, IsRegularCyclicFourSupport H S := by
  obtain ⟨U,⟨ht,hc⟩,u,hu⟩ := h
  let := ht
  let := hc
  exact ⟨Set.range u,regularCyclicFourSupport_of_local_action hu⟩

/-- After large-packet deletion, a group with a cyclic transitive
four-point orbit has between one and the logarithmic cutoff of such supports. -/
theorem regularCyclicFourSupports_count_residual {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasCyclicTransitiveOrbit 4 H) (hsmall : ¬ HasLargeCyclicFourPacket H) :
    0 < Nat.card (regularCyclicFourSupports H) ∧
      Nat.card (regularCyclicFourSupports H) < 64*(Nat.log 2 n+1) := by
  obtain ⟨S,hS⟩ := exists_regularCyclicFourSupport_of_hasCyclicTransitiveOrbit h
  let : Nonempty (regularCyclicFourSupports H) := ⟨⟨S,hS⟩⟩
  exact ⟨Nat.card_pos,regularCyclicFourSupports_card_lt_of_not_large H hsmall⟩

/-- info: 'Erdos1162.regularCyclicFourSupports_count_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regularCyclicFourSupports_count_residual

end Erdos1162
