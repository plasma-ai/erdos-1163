module

public import Erdos1162.OrbitDeletion
public import Erdos1162.CanonicalSubgroups
public import Erdos1162.SymmetricBlocks
public import Erdos1162.OddKernelFixedImage
import Erdos1162.PGroupSubgroupCount
import Mathlib.Tactic.NormNum

/-!
# Packets of symmetric triples and their sign images

`SymmetricTripleProduct b t` is `S_b × S₃^t`, and `tripleSignMap` keeps the exterior and takes the
sign on each triple; it is surjective with kernel of order `3^t`. `HasBinarySignTriplePacket b t H`
says that `H ≤ S_{b+3t}` is a placed subgroup of this product whose sign image is a `2`-group, and
`card_hasBinarySignTriplePacket_le` bounds the number of such subgroups by the placements times the
number of subgroups of `S_{b+2t}` times the lift bound `repeatedTripleLiftBound t`, saving one label
per triple.
-/

@[expose] public section

open Equiv

namespace Erdos1162

abbrev SymmetricTripleProduct (b t : ℕ) := Perm (Fin b) × (Fin t → symmetricBlock 3)
abbrev TripleSignProduct (b t : ℕ) := Perm (Fin b) × (Fin t → Multiplicative (Fin 1 → ZMod 2))

/-- Keep the exterior and take the sign on every actual triple. -/
def tripleSignMap (b t : ℕ) : SymmetricTripleProduct b t →* TripleSignProduct b t :=
  (MonoidHom.id _).prodMap (blockMap fun _ => symmetricBlockSign 3)

theorem tripleSignMap_surjective (b t : ℕ) : Function.Surjective (tripleSignMap b t) := by
  rintro ⟨g,v⟩
  have h (i : Fin t) := symmetricBlockSign_surjective 3 (v i)
  choose x hx using h
  exact ⟨(g,x),Prod.ext rfl (funext hx)⟩

private def tripleSignKernelEquiv (b t : ℕ) :
    (tripleSignMap b t).ker ≃ (Fin t → (symmetricBlockSign 3).ker) where
  toFun g i := ⟨g.val.2 i, congrFun (congrArg Prod.snd (MonoidHom.mem_ker.mp g.property)) i⟩
  invFun x := ⟨(1,fun i => (x i).val), Prod.ext rfl (funext fun i => (x i).property)⟩
  left_inv g := Subtype.ext (Prod.ext
    (congrArg Prod.fst (MonoidHom.mem_ker.mp g.property)).symm rfl)
  right_inv _ := rfl

theorem card_tripleSignMap_ker (b t : ℕ) : Nat.card (tripleSignMap b t).ker = 3^t := by
  rw [Nat.card_congr (tripleSignKernelEquiv b t), Nat.card_fun, Nat.card_fin, threeBlockSign_card_ker]

def equalBlockLabel (d t : ℕ) : (Σ _ : Fin t, Fin d) ≃ Fin (d*t) :=
  (Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm t d)))

noncomputable def symmetricPacket (d t : ℕ) : (Fin t → symmetricBlock d) →* Perm (Fin (d*t)) :=
  (labelledPermHom (equalBlockLabel d t)).comp (blockMap fun _ => (symmetricBlock d).subtype)

private theorem symmetricPacket_injective (d t : ℕ) : Function.Injective (symmetricPacket d t) := by
  apply (labelledPermHom_injective (equalBlockLabel d t)).comp
  intro x y h
  exact funext fun i => Subtype.ext (congrFun h i)

/-- Realize the original triple actions on a marked support. -/
noncomputable def placeSymmetricTriples {b t : ℕ} (u : Fin (3*t) ↪ Fin (b+3*t)) :
    SymmetricTripleProduct b t →* Perm (Fin (b+3*t)) :=
  (supportChart u).permCongrHom.toMonoidHom.comp <| (Perm.sumCongrHom _ _).comp <|
    ((symmetricPacket 3 t).prodMap (MonoidHom.id _)).comp MulEquiv.prodComm.toMonoidHom

private noncomputable def signPairEquiv :
    symmetricBlock 2 ≃* Multiplicative (Fin 1 → ZMod 2) :=
  MulEquiv.ofBijective (symmetricBlockSign 2) ⟨(MonoidHom.ker_eq_bot_iff _).mp
    (Subgroup.card_eq_one.mp cyclicBlockSign_card_ker), symmetricBlockSign_surjective 2⟩

private noncomputable def realizeTripleSigns (b t : ℕ) : TripleSignProduct b t →* Perm (Fin (b+2*t)) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_comm (2*t) b))).permCongrHom.toMonoidHom.comp <|
    (Perm.sumCongrHom _ _).comp <|
    (((symmetricPacket 2 t).comp (blockMap fun _ => signPairEquiv.symm.toMonoidHom)).prodMap
      (MonoidHom.id _)).comp MulEquiv.prodComm.toMonoidHom

private theorem realizeTripleSigns_injective (b t : ℕ) : Function.Injective (realizeTripleSigns b t) := by
  let h₁ : (Fin t → Multiplicative (Fin 1 → ZMod 2)) →* Perm (Fin (2*t)) :=
    (symmetricPacket 2 t).comp (blockMap fun _ => signPairEquiv.symm.toMonoidHom)
  have h₁i : Function.Injective h₁ := by
    apply (symmetricPacket_injective 2 t).comp
    exact fun _ _ h => funext fun i => signPairEquiv.symm.injective (congrFun h i)
  have h₂i : Function.Injective (h₁.prodMap (MonoidHom.id (Perm (Fin b)))) :=
    Function.Injective.prodMap h₁i (fun _ _ h => h)
  exact (finSumFinEquiv.trans (finCongr (Nat.add_comm (2*t) b))).permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp (h₂i.comp MulEquiv.prodComm.injective))

/-- A marked packet of symmetric triples whose joint sign image is binary. -/
def HasBinarySignTriplePacket (b t : ℕ) (H : Subgroup (Perm (Fin (b+3*t)))) : Prop :=
  ∃ (u : Fin (3*t) ↪ Fin (b+3*t)) (S : Subgroup (SymmetricTripleProduct b t)),
    IsPGroup 2 (S.map (tripleSignMap b t)) ∧ S.map (placeSymmetricTriples u) = H

/-- The cost of lifting a binary sign image through a fixed packet of triples. -/
def repeatedTripleLiftBound (t : ℕ) : ℕ := ((t+1)*3^((t+1)^2/4))*3^t

/-- Marking and compressing the literal packet reduces the ambient degree
by one label per triple. The lift multiplier is independent of the exterior. -/
theorem card_hasBinarySignTriplePacket_le (b t : ℕ) :
    Nat.card {H // HasBinarySignTriplePacket b t H} ≤
      (b+3*t).descFactorial (3*t) *
        (Nat.card (Subgroup (Perm (Fin (b+2*t)))) * repeatedTripleLiftBound t) := by
  classical
  let A := {H : Subgroup (Perm (Fin (b+3*t))) // HasBinarySignTriplePacket b t H}
  let B := {S : Subgroup (SymmetricTripleProduct b t) // IsPGroup 2 (S.map (tripleSignMap b t))}
  let Code := (Fin (3*t) ↪ Fin (b+3*t)) × B
  let build (z : Code) := z.2.val.map (placeSymmetricTriples z.1)
  have hw (H : A) : ∃ z : Code, build z = H.val := by
    obtain ⟨u,S,hS,hH⟩ := H.property
    exact ⟨(u,⟨S,hS⟩),hH⟩
  have hinj : Function.Injective (fun H : A => (hw H).choose) := fun H J e =>
    Subtype.ext ((hw H).choose_spec.symm.trans ((congrArg build e).trans (hw J).choose_spec))
  have hodd : Odd (Nat.card (tripleSignMap b t).ker) := by
    rw [card_tripleSignMap_ker]
    exact (by decide : Odd (3:ℕ)).pow
  have hcard := card_binary_image_subgroups_le_of_odd_ker (tripleSignMap b t)
    (tripleSignMap_surjective b t) hodd
  have hQ : Nat.card (Subgroup (TripleSignProduct b t)) ≤ Nat.card (Subgroup (Perm (Fin (b+2*t)))) :=
    Nat.card_le_card_of_injective _ (Subgroup.map_injective (realizeTripleSigns_injective b t))
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hker := card_subgroups_pGroup_le 3 t (card_tripleSignMap_ker b t)
  apply (Nat.card_le_card_of_injective _ hinj).trans
  change Nat.card Code ≤ _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (3*t) ↪ Fin (b+3*t)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul hQ
    (Nat.mul_le_mul hker (card_tripleSignMap_ker b t).le)))

end Erdos1162
