module

public import Erdos1162.TransitiveConstituent
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic

/-!
# Labelled orbit words for permutation groups with bounded orbits

A word records a labelled partition of `Fin b` into orbits of size less than `C` and a transitive
permutation group satisfying `P` on each fibre. For a group with these orbit and image conditions,
`actualWord` records its restriction images, and the simultaneous restrictions embed it as a
subdirect product whose action on the labelled fibres recovers the group (`recover_actual`). The
number of words is at most `(b+1)^(2*b) * (2^(C!))^b` (`word_card_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.BoundedOrbitWords

/-! A word records the actual labelled orbit partition and its transitive images.
The associated product image retains the correlations among all the orbits. -/

abbrev OrbitMaps (b : ℕ) := Σ t : Fin (b+1), Fin b → Fin t.val

abbrev Fiber {b : ℕ} (f : OrbitMaps b) (i : Fin f.1.val) :=
  {x : Fin b // f.2 x = i}

abbrev Shape (C b : ℕ) :=
  {f : OrbitMaps b // ∀ i, Nonempty (Fiber f i) ∧ Nat.card (Fiber f i) < C}

abbrev Letters (P : (Y : Type) → Subgroup (Perm Y) → Prop) {C b : ℕ} (f : Shape C b) :=
  {U : ∀ i, Subgroup (Perm (Fiber f.val i)) //
    ∀ i, IsPretransitive (U i) (Fiber f.val i) ∧ P (Fiber f.val i) (U i)}

abbrev Word (P : (Y : Type) → Subgroup (Perm Y) → Prop) (C b : ℕ) :=
  Σ f : Shape C b, Letters P f

noncomputable def orbitNumber {b : ℕ} (H : Subgroup (Perm (Fin b))) :=
  Finite.equivFin (orbitRel.Quotient H (Fin b))

noncomputable def orbitLabel {b : ℕ} (H : Subgroup (Perm (Fin b))) (x : Fin b) :
    Fin (Nat.card (orbitRel.Quotient H (Fin b))) :=
  orbitNumber H (Quotient.mk'' x)

theorem orbitLabel_eq {b : ℕ} (H : Subgroup (Perm (Fin b))) (x y : Fin b) :
    orbitLabel H x = orbitLabel H y ↔ ∃ g : H, g.val y = x := by
  change orbitNumber H (Quotient.mk'' x) = orbitNumber H (Quotient.mk'' y) ↔ _
  exact (orbitNumber H).injective.eq_iff.trans Quotient.eq''

noncomputable def actualMap {b : ℕ} (H : Subgroup (Perm (Fin b))) : OrbitMaps b :=
  ⟨⟨_,Nat.lt_succ_of_le (card_orbitRel_quotient_le (G := H))⟩,orbitLabel H⟩

noncomputable def actualShape {C b : ℕ} (H : Subgroup (Perm (Fin b)))
    (hcut : HasOrbitCutoff C H) : Shape C b := by
  refine ⟨actualMap H,fun i => ?_⟩
  have hs : Function.Surjective (orbitLabel H) :=
    (orbitNumber H).surjective.comp Quotient.mk''_surjective
  obtain ⟨x,hx⟩ := hs i
  refine ⟨⟨⟨x,hx⟩⟩,?_⟩
  let e : Fiber (actualMap H) i ≃ orbit H x :=
    Equiv.subtypeEquivRight fun y => by
      change (orbitLabel H y = i) ↔ y ∈ orbit H x
      rw [← hx,orbitLabel_eq]
      exact MulAction.mem_orbit_iff.symm
  exact (Nat.card_congr e).trans_lt (hcut x)

noncomputable def restrict {b : ℕ} (H : Subgroup (Perm (Fin b)))
    (i : Fin (Nat.card (orbitRel.Quotient H (Fin b)))) : H →* Perm (Fiber (actualMap H) i) where
  toFun g := g.val.subtypePerm (fun x => by
    change (orbitLabel H (g.val x) = i) ↔ orbitLabel H x = i
    rw [(orbitLabel_eq H (g.val x) x).mpr ⟨g,rfl⟩])
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Record the original point labels and the exact restriction image on each orbit. -/
noncomputable def actualWord {P : (Y : Type) → Subgroup (Perm Y) → Prop} {C b : ℕ}
    (G : Subgroup (Perm (Fin b))) (hcut : HasOrbitCutoff C G)
    (hP : ∀ i, P (Fiber (actualMap G) i) (restrict G i).range) : Word P C b := by
  refine ⟨actualShape G hcut,⟨fun i => (restrict G i).range,fun i => ⟨?_,hP i⟩⟩⟩
  let p := restrict G i
  change IsPretransitive p.range (Fiber (actualMap G) i)
  constructor
  intro x y
  obtain ⟨g,hg⟩ := (orbitLabel_eq G y.val x.val).mp (y.property.trans x.property.symm)
  exact ⟨p.rangeRestrict g,Subtype.ext hg⟩

/-- The simultaneous restrictions into the product of the actual orbit images. -/
noncomputable def actualProduct {b : ℕ} (G : Subgroup (Perm (Fin b))) :
    G →* ∀ i, (restrict G i).range :=
  MonoidHom.pi fun i => (restrict G i).rangeRestrict

theorem actualProduct_injective {b : ℕ} (G : Subgroup (Perm (Fin b))) :
    Function.Injective (actualProduct G) := by
  intro g h he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let i := orbitLabel G x
  let y : Fiber (actualMap G) i := ⟨x,rfl⟩
  change (fun i => (restrict G i).rangeRestrict g) =
    (fun i => (restrict G i).rangeRestrict h) at he
  exact congrArg (fun p : (restrict G i).range => (p.val y).val) (congrFun he i)

theorem actualProduct_range_subdirect {b : ℕ} (G : Subgroup (Perm (Fin b)))
    (i : Fin (Nat.card (orbitRel.Quotient G (Fin b)))) :
    Function.Surjective (fun s : (actualProduct G).range => s.val i) := by
  intro y
  obtain ⟨g,hg⟩ := (restrict G i).rangeRestrict_surjective y
  exact ⟨(actualProduct G).rangeRestrict g,hg⟩

/-- Let each coordinate act on its recorded fibre of the original points. -/
noncomputable def realize {P : (Y : Type) → Subgroup (Perm Y) → Prop} {C b : ℕ}
    (q : Word P C b) : (∀ i, q.2.val i) →* Perm (Fin b) :=
  (Equiv.sigmaFiberEquiv q.1.val.2).permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sigmaCongrRightHom (Fiber q.1.val)).comp
      { toFun := fun g i => (g i).val
        map_one' := rfl
        map_mul' := fun _ _ => rfl })

theorem recover_actual {P : (Y : Type) → Subgroup (Perm Y) → Prop} {C b : ℕ}
    (G : Subgroup (Perm (Fin b))) (hcut : HasOrbitCutoff C G)
    (hP : ∀ i, P (Fiber (actualMap G) i) (restrict G i).range) :
    (actualProduct G).range.map (realize (actualWord G hcut hP)) = G := by
  have he : (realize (actualWord G hcut hP)).comp (actualProduct G) = G.subtype := by
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro x
    rfl
  rw [← MonoidHom.range_comp,he,Subgroup.range_subtype]

theorem sum_card_fibre {C b : ℕ} (f : Shape C b) :
    (∑ i : Fin f.val.1.val, Nat.card (Fiber f.val i)) = b :=
  Nat.card_sigma.symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv f.val.2)).trans (Nat.card_fin b))

private theorem shape_card_le (C b : ℕ) : Nat.card (Shape C b) ≤ (b+1)^(2*b) := by
  apply (Finite.card_subtype_le _).trans
  rw [Nat.card_sigma]
  have h (t : Fin (b+1)) : Nat.card (Fin b → Fin t.val) ≤ (b+1)^b := by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
    exact Nat.pow_le_pow_left t.isLt.le _
  calc
    _ ≤ ∑ _t : Fin (b+1), (b+1)^b := Finset.sum_le_sum (fun t _ => h t)
    _ = (b+1)*(b+1)^b := by simp
    _ = (b+1)^(b+1) := (pow_succ' (b+1) b).symm
    _ ≤ (b+1)^(2*b) := by
      by_cases hb : b = 0
      · simp [hb]
      · exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem subgroup_card_le {Y : Type} [Finite Y] (C : ℕ) (hC : Nat.card Y ≤ C) :
    Nat.card (Subgroup (Perm Y)) ≤ 2^C.factorial := by
  classical
  let := Fintype.ofFinite Y
  let code (U : Subgroup (Perm Y)) := (U : Set (Perm Y))
  have hi : Function.Injective code := SetLike.coe_injective
  apply (Nat.card_le_card_of_injective code hi).trans
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (Nat.factorial_le hC)

private theorem letters_card_le (P : (Y : Type) → Subgroup (Perm Y) → Prop)
    {C b : ℕ} (f : Shape C b) : Nat.card (Letters P f) ≤ (2^C.factorial)^b := by
  apply (Finite.card_subtype_le _).trans
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _i : Fin f.val.1.val, 2^C.factorial :=
      Finset.prod_le_prod (fun i _ => subgroup_card_le C (f.property i).2.le)
    _ = (2^C.factorial)^f.val.1.val := by simp
    _ ≤ (2^C.factorial)^b := Nat.pow_le_pow_right (by positivity) (by have := f.val.1.isLt; omega)

theorem word_card_le (P : (Y : Type) → Subgroup (Perm Y) → Prop) (C b : ℕ) :
    Nat.card (Word P C b) ≤ (b+1)^(2*b)*(2^C.factorial)^b := by
  classical
  let : Fintype (Shape C b) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _f : Shape C b, (2^C.factorial)^b := Finset.sum_le_sum (fun f _ => letters_card_le P f)
    _ = Nat.card (Shape C b)*(2^C.factorial)^b := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (shape_card_le C b)

end Erdos1162.BoundedOrbitWords
