module

public import Erdos1162.RepeatedTriplePacket
import all Erdos1162.RepeatedTriplePacket

/-!
# Compressed triple sign images

For a subgroup `B` of `TripleSignProduct b t = S_b × (ℤ/2)^t`, `tripleSignClassCount B` counts the
distinct sign characters of its triple coordinates, and a chart marks the classes of equal sign
(`exists_tripleSignChart`). Keeping one coordinate per class and inflating back recovers `B`
(`map_compressTripleSigns_recover`). Since each compressed sign is realized by two permutation
labels, `card_tripleSignImages_classCount_le` bounds the subgroups with `d` classes by
`d^t |Sub(S_(b+2d))|`, also for 2-group images (`card_binary_tripleSignImages_classCount_le`).
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Two actual triple coordinates have the same sign on the entire image. -/
def SameTripleSign {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) (i j : Fin t) : Prop :=
  ∀ x : B, x.val.2 i = x.val.2 j

def tripleSignSetoid {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) : Setoid (Fin t) where
  r := SameTripleSign B
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩

/-- The number of distinct sign characters of the actual triple coordinates. -/
noncomputable def tripleSignClassCount {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) : ℕ :=
  Nat.card (Quotient (tripleSignSetoid B))

/-- A chart marks precisely the fibres of the actual equality of signs. -/
def IsTripleSignChart {b t d : ℕ} (B : Subgroup (TripleSignProduct b t)) (r : Fin t → Fin d) : Prop :=
  Function.Surjective r ∧ ∀ i j, r i = r j ↔ SameTripleSign B i j

theorem exists_tripleSignChart {b t d : ℕ} (B : Subgroup (TripleSignProduct b t))
    (hd : tripleSignClassCount B = d) : ∃ r : Fin t → Fin d, IsTripleSignChart B r := by
  classical
  let p : Fin t → Quotient (tripleSignSetoid B) := Quotient.mk _
  let e : Quotient (tripleSignSetoid B) ≃ Fin d := Finite.equivFinOfCardEq hd
  refine ⟨e ∘ p, e.surjective.comp Quotient.mk_surjective, ?_⟩
  intro i j
  constructor
  · intro h
    exact Quotient.exact (e.injective h)
  · intro h
    exact congrArg e (Quotient.sound h)

theorem tripleSignClassCount_le {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) :
    tripleSignClassCount B ≤ t := by
  obtain ⟨r,hr⟩ := exists_tripleSignChart B rfl
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective r hr.1

theorem tripleSignClassCount_pos {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) (ht : 0 < t) :
    0 < tripleSignClassCount B := by
  let x : Fin t := ⟨0, ht⟩
  let : Nonempty (Quotient (tripleSignSetoid B)) := ⟨Quotient.mk _ x⟩
  exact Nat.card_pos

/-- Repeat each compressed sign on all coordinates carrying its class label. -/
def inflateTripleSigns (b : ℕ) {t d : ℕ} (r : Fin t → Fin d) :
    TripleSignProduct b d →* TripleSignProduct b t :=
  (MonoidHom.id _).prodMap {
    toFun := fun v i => v (r i)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

theorem inflateTripleSigns_injective (b : ℕ) {t d : ℕ} {r : Fin t → Fin d}
    (hr : Function.Surjective r) : Function.Injective (inflateTripleSigns b r) := by
  intro x y h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun z : TripleSignProduct b t => z.1) h
  · funext j
    obtain ⟨i,rfl⟩ := hr j
    exact congrFun (congrArg Prod.snd h) i

/-- Keep the exterior and one sign coordinate for each class. -/
noncomputable def compressTripleSigns (b : ℕ) {t d : ℕ} {r : Fin t → Fin d}
    (hr : Function.Surjective r) : TripleSignProduct b t →* TripleSignProduct b d :=
  inflateTripleSigns b (Function.surjInv hr)

/-- An actual subgroup is recovered from its chart and its compressed subgroup. -/
theorem map_compressTripleSigns_recover {b t d : ℕ} (B : Subgroup (TripleSignProduct b t))
    {r : Fin t → Fin d} (hr : Function.Surjective r)
    (hconstant : ∀ i j, r i = r j → SameTripleSign B i j) :
    (B.map (compressTripleSigns b hr)).map (inflateTripleSigns b r) = B := by
  have hfix (x : TripleSignProduct b t) (hx : x ∈ B) :
      (inflateTripleSigns b r) ((compressTripleSigns b hr) x) = x := by
    refine Prod.ext rfl ?_
    funext i
    exact hconstant _ _ (Function.surjInv_eq hr (r i)) ⟨x,hx⟩
  rw [Subgroup.map_map]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (inflateTripleSigns b r) ((compressTripleSigns b hr) y) ∈ B
    rwa [hfix y hy]
  · intro hx
    exact ⟨x,hx,hfix x hx⟩

/-- Each compressed sign is realized faithfully by two permutation labels. -/
theorem card_subgroups_tripleSignProduct_le (b d : ℕ) :
    Nat.card (Subgroup (TripleSignProduct b d)) ≤ Nat.card (Subgroup (Perm (Fin (b+2*d)))) :=
  Nat.card_le_card_of_injective _ (Subgroup.map_injective (realizeTripleSigns_injective b d))

/-- A chart and a compressed group suffice to count every image of the given class count. -/
theorem card_tripleSignImages_classCount_le (b t d : ℕ) :
    Nat.card {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d} ≤
      d^t * Nat.card (Subgroup (Perm (Fin (b+2*d)))) := by
  classical
  let A := {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d}
  let Chart := {r : Fin t → Fin d // Function.Surjective r}
  let Code := Chart × Subgroup (TripleSignProduct b d)
  let decode (z : Code) := z.2.map (inflateTripleSigns b z.1.val)
  have cover (B : A) : ∃ z : Code, decode z = B.val := by
    obtain ⟨r,hr,hf⟩ := exists_tripleSignChart B.val B.property
    refine ⟨(⟨r,hr⟩, B.val.map (compressTripleSigns b hr)), ?_⟩
    exact map_compressTripleSigns_recover B.val hr (fun i j h => (hf i j).mp h)
  have hencode : Function.Injective (fun B : A => (cover B).choose) := by
    intro B J he
    exact Subtype.ext ((cover B).choose_spec.symm.trans
      ((congrArg decode he).trans (cover J).choose_spec))
  have hcharts : Nat.card Chart ≤ d^t := by
    have h := Nat.card_le_card_of_injective (Subtype.val : Chart → Fin t → Fin d) Subtype.val_injective
    simpa only [Nat.card_fun, Nat.card_fin] using h
  apply (Nat.card_le_card_of_injective _ hencode).trans
  change Nat.card Code ≤ _
  rw [Nat.card_prod]
  exact Nat.mul_le_mul hcharts (card_subgroups_tripleSignProduct_le b d)

/-- The same bound applies when the actual sign image has binary order. -/
theorem card_binary_tripleSignImages_classCount_le (b t d : ℕ) :
    Nat.card {B : Subgroup (TripleSignProduct b t) // IsPGroup 2 B ∧ tripleSignClassCount B = d} ≤
      d^t * Nat.card (Subgroup (Perm (Fin (b+2*d)))) := by
  let f (B : {B : Subgroup (TripleSignProduct b t) // IsPGroup 2 B ∧ tripleSignClassCount B = d}) :
      {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d} := ⟨B.val,B.property.2⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (card_tripleSignImages_classCount_le b t d)
  intro B J h
  apply Subtype.ext
  exact congrArg (fun z : {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d} =>
    z.val) h

end Erdos1162
