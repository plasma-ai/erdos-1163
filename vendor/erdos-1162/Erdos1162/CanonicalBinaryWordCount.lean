module

public import Erdos1162.BoundedBinaryOrbitCount

/-!
# Canonical form of the binary fixed-word bound

`CanonicalBinaryFixedWordBound C A` is the fixed-word bound with each transitive 2-group acting on a
numbered set `Fin (n i)`. A factorwise isomorphism carries subdirect subgroups injectively to
subdirect subgroups (`subdirect_card_le_of_factor_equiv`), so numbering the points of each orbit and
transporting the action by conjugation recovers `BinaryFixedWordBound C A`
(`BinaryFixedWordBound.of_canonical`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

/-- The fixed-word bound with each action carried by a numbered finite set. -/
def CanonicalBinaryFixedWordBound (C : ℕ) (A : ℝ) : Prop :=
  ∀ {t : ℕ} (n : Fin t → ℕ) (U : ∀ i, Subgroup (Perm (Fin (n i)))) {b : ℕ},
    1 ≤ b → (∑ i, n i) = b → (∀ i, 0 < n i) → (∀ i, n i ≤ C) →
    (∀ i, IsPGroup 2 (U i)) → (∀ i x y, ∃ g : U i, g.val x = y) →
    (Nat.card (SubdirectFamily (fun i => ↥(U i))) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)

/-- A factorwise isomorphism carries each subdirect subgroup to a distinct
subdirect subgroup, retaining every projection condition. -/
theorem subdirect_card_le_of_factor_equiv {ι : Type*}
    {F K : ι → Type*} [∀ i, Group (F i)] [∀ i, Group (K i)] [Finite (SubdirectFamily K)]
    (e : ∀ i, F i ≃* K i) : Nat.card (SubdirectFamily F) ≤ Nat.card (SubdirectFamily K) := by
  let E := MulEquiv.piCongrRight e
  let f (S : SubdirectFamily F) : SubdirectFamily K := by
    refine ⟨S.val.map E.toMonoidHom, fun i y => ?_⟩
    obtain ⟨x,hx⟩ := S.property i ((e i).symm y)
    refine ⟨⟨E x.val,⟨x.val,x.property,rfl⟩⟩,?_⟩
    change x.val i = (e i).symm y at hx
    change e i (x.val i) = y
    rw [hx,MulEquiv.apply_symm_apply]
  apply Nat.card_le_card_of_injective f
  intro S T hST
  exact Subtype.ext (Subgroup.map_injective E.injective (congrArg Subtype.val hST))

/-- Number the points within each orbit and transport its action by conjugation. -/
theorem BinaryFixedWordBound.of_canonical {C : ℕ} {A : ℝ}
    (h : CanonicalBinaryFixedWordBound C A) : BinaryFixedWordBound C A := by
  intro t X _ U b hb hsum hne hC hbinary htrans
  let n (i : Fin t) := Nat.card (X i)
  let e (i : Fin t) : X i ≃ Fin (n i) := Finite.equivFin (X i)
  let V (i : Fin t) : Subgroup (Perm (Fin (n i))) := (U i).map (e i).permCongrHom.toMonoidHom
  let eG (i : Fin t) : U i ≃* V i := (e i).permCongrHom.subgroupMap (U i)
  have hn (i : Fin t) : 0 < n i :=
    let := hne i
    Nat.card_pos
  have hV (i : Fin t) : IsPGroup 2 (V i) := (hbinary i).of_equiv (eG i)
  have ht (i : Fin t) (x y : Fin (n i)) : ∃ g : V i, g.val x = y := by
    let := htrans i
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (U i) ((e i).symm x) ((e i).symm y)
    refine ⟨eG i g,?_⟩
    change g.val ((e i).symm x) = (e i).symm y at hg
    change e i (g.val ((e i).symm x)) = y
    rw [hg,Equiv.apply_symm_apply]
  have hcard := subdirect_card_le_of_factor_equiv eG
  exact (show (Nat.card (SubdirectFamily (fun i => ↥(U i))) : ℝ) ≤
    Nat.card (SubdirectFamily (fun i => ↥(V i))) by exact_mod_cast hcard).trans
      (h n V hb hsum hn hC hV ht)

/-- info: 'Erdos1162.BinaryFixedWordBound.of_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFixedWordBound.of_canonical

end Erdos1162
