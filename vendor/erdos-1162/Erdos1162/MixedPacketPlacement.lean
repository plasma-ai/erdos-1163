module

public import Erdos1162.MixedTernaryPacket
public import Erdos1162.OrbitDeletion

/-!
# Placement and counting of mixed ternary packets

Defines `packetPerm`, the action of cyclic triples and alternating quadruples, and `placePacket`,
its placement beside an exterior. For `c` triples, `t` quadruples and `w = 3c+4t`,
`card_hasMixedPacketOver_le` bounds the count for `HasMixedPacketOver` by `(b+w).descFactorial w`
times the exterior family count times `mixedPacketBound c t`, assuming each exterior satisfies
`BinaryTripleExterior`. For `HasMixedPacket`, `card_hasMixedPacket_le` uses the same upper bound
with the exterior count replaced by the number of all subgroups of `S_b`.
-/

@[expose] public section

open Equiv

namespace Erdos1162

abbrev PacketPoints (c t : ℕ) :=
  (Fin c × Multiplicative (ZMod 3)) ⊕ (Fin t × Fin 4)

/-- Translation on each triple and the natural action on each quadruple. -/
noncomputable def packetPerm (c t : ℕ) : MixedTernaryPacket c t →* Perm (Fin (3*c+4*t)) := by
  classical
  let e : PacketPoints c t ≃ Fin (3*c+4*t) := Fintype.equivFinOfCardEq (by
    change Fintype.card ((Fin c × ZMod 3) ⊕ (Fin t × Fin 4)) = _
    simp [Nat.mul_comm])
  let act : MixedTernaryPacket c t →* Perm (PacketPoints c t) := {
    toFun x := Equiv.sumCongr
      (Equiv.prodCongrRight fun i => MulAction.toPerm (x.1 i))
      (Equiv.prodCongrRight fun i => (x.2 i).val)
    map_one' := by ext z; rcases z with ⟨i,x⟩ | ⟨i,x⟩ <;> simp [MulAction.toPerm_apply]
    map_mul' x y := by ext z; rcases z with ⟨i,z⟩ | ⟨i,z⟩ <;> simp [MulAction.toPerm_apply,mul_assoc] }
  exact e.permCongrHom.toMonoidHom.comp act

/-- Act separately on the marked support and its complement. -/
noncomputable def placePacket {b c t : ℕ} (u : Fin (3*c+4*t) ↪ Fin (b+(3*c+4*t)))
    (J : Subgroup (Perm (Fin b))) : J × MixedTernaryPacket c t →* Perm (Fin (b+(3*c+4*t))) :=
  (supportChart u).permCongrHom.toMonoidHom.comp <| (Perm.sumCongrHom _ _).comp <|
    ((packetPerm c t).prodMap J.subtype).comp MulEquiv.prodComm.toMonoidHom

/-- The subgroup has the indicated triple and quadruple orbits, with an exterior
projection in the specified family on the complementary labels. -/
def HasMixedPacketOver (b c t : ℕ) (P : Subgroup (Perm (Fin b)) → Prop)
    (H : Subgroup (Perm (Fin (b+(3*c+4*t))))) : Prop :=
  ∃ (u : Fin (3*c+4*t) ↪ Fin (b+(3*c+4*t))) (J : Subgroup (Perm (Fin b))), P J ∧
    ∃ S : Subgroup (J × MixedTernaryPacket c t), Function.Surjective (fun h : S => h.val.1) ∧
      (∀ i : Fin c, Function.Surjective (fun h : S => h.val.2.1 i)) ∧
      (∀ i : Fin t, Function.Surjective (fun h : S => h.val.2.2 i)) ∧ S.map (placePacket u J) = H

/-- The exterior admits a faithful representation by binary actions and full symmetric triples. -/
abbrev HasMixedPacket (b c t : ℕ) := HasMixedPacketOver b c t (fun J => BinaryTripleExterior J)

/-- Sum the literal packet fibres over exterior groups and injections of
the packet labels. Only the deleted labels need to be ordered. -/
theorem card_hasMixedPacketOver_le (b c t : ℕ) (P : Subgroup (Perm (Fin b)) → Prop)
    (hP : ∀ J, P J → BinaryTripleExterior J) :
    Nat.card {H // HasMixedPacketOver b c t P H} ≤ (b+(3*c+4*t)).descFactorial (3*c+4*t) *
      Nat.card {J // P J} *
        mixedPacketBound c t := by
  classical
  let X := {H // HasMixedPacketOver b c t P H}
  let Y := {K : Subgroup (MixedTernaryPacket c t) // ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i)}
  let Code := ((Fin (3*c+4*t) ↪ Fin (b+(3*c+4*t))) × {J // P J}) × Y
  let build (z : Code) := (((⊤ : Subgroup z.1.2.val).prod z.2.val).map (placePacket z.1.1 z.1.2.val))
  have cover (H : X) : ∃ z : Code, build z = H.val := by
    obtain ⟨u,J,hJ,S,hfirst,_,hloc,he⟩ := H.property
    let K := S.map (MonoidHom.snd ..)
    have hk (i : Fin t) : Function.Surjective (fun h : K => h.val.2 i) := by
      intro v
      obtain ⟨s,h⟩ := hloc i v
      exact ⟨(MonoidHom.snd ..).subgroupMap S s,h⟩
    refine ⟨((u,⟨J,hJ⟩),⟨K,hk⟩),?_⟩
    exact (congrArg (Subgroup.map (placePacket u J)) (mixed_packet_splits (hP J hJ) S hfirst hloc).symm).trans he
  have hi : Function.Injective (fun H : X => (cover H).choose) := fun H U e => Subtype.ext
    ((cover H).choose_spec.symm.trans ((congrArg build e).trans (cover U).choose_spec))
  apply (Nat.card_le_card_of_injective _ hi).trans
  change Nat.card (((Fin _ ↪ Fin _) × {J // P J}) × Y) ≤ _
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _ ↪ Fin _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_mixed_ternary_packet_le c t)

/-- Summing over every possible exterior gives the unrestricted packet count. -/
theorem card_hasMixedPacket_le (b c t : ℕ) :
    Nat.card {H // HasMixedPacket b c t H} ≤ (b+(3*c+4*t)).descFactorial (3*c+4*t) *
      Nat.card (Subgroup (Perm (Fin b))) * mixedPacketBound c t := by
  apply (card_hasMixedPacketOver_le b c t _ (fun _ h => h)).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective))

end Erdos1162
