module

public import Erdos1162.CyclicFourCharacterBudget
public import Erdos1162.OrbitDeletion
import all Erdos1162.AbelianHallFibre
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.SetLike.Fintype

/-!
# Counting subgroups with a cyclic-four packet

`cyclicFourPacketPerm` acts by translations on `a` labelled four-point blocks, and
`placeCyclicFourPacket` combines this action with `S_b` on the complement.
`HasCyclicFourPacket b a H` requires `H` to lie in the image of `S_b × (ℤ/4)^a` for some placement.
With `(n)_k` denoting the falling factorial, `card_cyclic_four_packet_le` bounds the number of such
subgroups by `(b + 4a)_(4a) · |Sub(S_b)| · |Sub((ℤ/4)^a)| · (2^⌊b/2⌋)^a`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators

namespace Erdos1162

noncomputable def cyclicFourPacketLabels (a : ℕ) : Fin a × MulZMod4 ≃ Fin (4*a) :=
  Finite.equivFinOfCardEq (by rw [Nat.card_prod,Nat.card_fin,natCard_mulZMod4,mul_comm])

/-- Separate cyclic translations act on the actual marked four-point blocks. -/
noncomputable def cyclicFourPacketPerm (a : ℕ) : MulZMod4Pow a →* Perm (Fin (4*a)) := by
  let act : MulZMod4Pow a →* Perm (Fin a × MulZMod4) :=
    { toFun := fun x => Equiv.prodCongrRight fun i => MulAction.toPerm (Multiplicative.ofAdd (x.toAdd i))
      map_one' := by ext z <;> simp [MulAction.toPerm_apply]
      map_mul' x y := by ext z <;> simp [MulAction.toPerm_apply,mul_assoc] }
  exact (cyclicFourPacketLabels a).permCongrHom.toMonoidHom.comp act

theorem cyclicFourPacketPerm_apply (a : ℕ) (x : MulZMod4Pow a)
    (i : Fin a) (z : MulZMod4) :
    cyclicFourPacketPerm a x (cyclicFourPacketLabels a (i,z)) =
      cyclicFourPacketLabels a (i,Multiplicative.ofAdd (x.toAdd i)*z) := by
  change cyclicFourPacketLabels a ((Equiv.prodCongrRight fun j =>
    MulAction.toPerm (Multiplicative.ofAdd (x.toAdd j))) ((cyclicFourPacketLabels a).symm
      (cyclicFourPacketLabels a (i,z)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Place a labelled cyclic-four packet and the unrestricted exterior on
their original disjoint supports. -/
noncomputable def placeCyclicFourPacket {b a : ℕ} (u : Fin (4*a) ↪ Fin (b+4*a)) :
    Perm (Fin b) × MulZMod4Pow a →* Perm (Fin (b+4*a)) :=
  (supportAction u (cyclicFourPacketPerm a).range).comp
    ((MonoidHom.id _).prodMap (cyclicFourPacketPerm a).rangeRestrict)

/-- The selected supports admit the regular cyclic action on each block.
The action on their complement is unrestricted. -/
def HasCyclicFourPacket (b a : ℕ) (H : Subgroup (Perm (Fin (b+4*a)))) : Prop :=
  ∃ u : Fin (4*a) ↪ Fin (b+4*a), H ≤ (placeCyclicFourPacket u).range

theorem hasCyclicFourPacket_of_action {b a : ℕ} (H : Subgroup (Perm (Fin (b+4*a))))
    (u : Fin (4*a) ↪ Fin (b+4*a))
    (h : ∀ g ∈ H, ∃ x : MulZMod4Pow a, ∀ i, g (u i) = u (cyclicFourPacketPerm a x i)) :
    HasCyclicFourPacket b a H := by
  refine ⟨u,?_⟩
  intro g hg
  obtain ⟨x,hx⟩ := h g hg
  obtain ⟨k,hk⟩ := exists_supportAction u (cyclicFourPacketPerm a).range g
    ((cyclicFourPacketPerm a).rangeRestrict x) hx
  exact ⟨(k,x),hk⟩

private theorem cyclic_four_product_card_le (b a : ℕ) :
    Nat.card (Subgroup (Perm (Fin b) × MulZMod4Pow a)) ≤
      Nat.card (Subgroup (Perm (Fin b))) * Nat.card (Subgroup (MulZMod4Pow a)) *
        (2^(b/2))^a := by
  classical
  let T := MulZMod4Pow a
  let G := Perm (Fin b)
  let groupCode (H : Subgroup (G × T)) : Σ J : Subgroup G, AbelianHallFibre J T :=
    ⟨H.map (MonoidHom.fst G T),H,rfl⟩
  have hi : Function.Injective groupCode := fun _ _ h => congrArg (fun x => x.2.val) h
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  let (J : Subgroup G) (N : Subgroup T) : Fintype (J →* T ⧸ N) := by
    let : Fintype J := Fintype.ofFinite _
    let : Fintype (T ⧸ N) := Fintype.ofFinite _
    exact Fintype.ofInjective (fun f : J →* T ⧸ N => (f : J → T ⧸ N)) DFunLike.coe_injective
  have hFibre (J : Subgroup G) : Nat.card (AbelianHallFibre J T) ≤
      Nat.card (Subgroup T) * (2^(b/2))^a := by
    apply (Nat.card_le_card_of_injective AbelianHallFibre.code AbelianHallFibre.code_injective).trans
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Subgroup T, (2^(b/2))^a :=
        Finset.sum_le_sum fun N _ => card_hom_mulZMod4Pow_quotient_le J N
      _ = _ := by simp [Nat.card_eq_fintype_card]
  apply (Nat.card_le_card_of_injective groupCode hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Subgroup G, Nat.card (Subgroup T) * (2^(b/2))^a :=
      Finset.sum_le_sum fun J _ => hFibre J
    _ = _ := by
      change (∑ _ : Subgroup G, Nat.card (Subgroup T) * (2^(b/2))^a) =
        Nat.card (Subgroup G) * Nat.card (Subgroup T) * (2^(b/2))^a
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_assoc]
      rfl

/-- Count actual packet supports, the exterior group, the intersection
with the packet, and the graph map to the packet quotient. -/
theorem card_cyclic_four_packet_le (b a : ℕ) :
    Nat.card {H // HasCyclicFourPacket b a H} ≤
      (b+4*a).descFactorial (4*a) * (Nat.card (Subgroup (Perm (Fin b))) *
        Nat.card (Subgroup (MulZMod4Pow a)) * (2^(b/2))^a) := by
  classical
  let X := {H // HasCyclicFourPacket b a H}
  let Code := (Fin (4*a) ↪ Fin (b+4*a)) × Subgroup (Perm (Fin b) × MulZMod4Pow a)
  let build (z : Code) := z.2.map (placeCyclicFourPacket z.1)
  let encode (H : X) : Code := ⟨H.property.choose,H.val.comap (placeCyclicFourPacket H.property.choose)⟩
  have recover (H : X) : build (encode H) = H.val :=
    Subgroup.map_comap_eq_self H.property.choose_spec
  have hinj : Function.Injective encode := fun H J h =>
    Subtype.ext ((recover H).symm.trans ((congrArg build h).trans (recover J)))
  have h := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _ ↪ Fin _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ (cyclic_four_product_card_le b a))

/-- info: 'Erdos1162.card_cyclic_four_packet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_cyclic_four_packet_le

end Erdos1162
