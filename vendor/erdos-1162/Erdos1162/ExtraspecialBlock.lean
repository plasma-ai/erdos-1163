module

public import Erdos1162.OrbitNormalizers
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The extraspecial block of degree eight

Defines the extraspecial group `block` of order 32 (`card_block`) as the affine shears `perm q w` of
the eight points `(ZMod 2)^2 × ZMod 2`, with product rule `perm_mul`, central element `flip`
interchanging the two points of every pair, and quotient map `quotient` onto `(ZMod 2)^4` whose
kernel is the center (`quotient_ker_eq_center`). Relabelling gives the transitive subgroup
`finBlock` of `Perm (Fin 8)` with quotient map `finQuotient`, whose kernel has order two
(`card_finQuotient_ker`).
-/

@[expose] public section

namespace Erdos1162.ExtraspecialBlock

abbrev Bit := ZMod 2
abbrev Plane := Bit × Bit
abbrev Point := Plane × Bit
abbrev Q := Plane × Plane

def dot (v x : Plane) : Bit := v.1 * x.1 + v.2 * x.2

/-- An affine shear on four pairs of points. -/
def perm (q : Q) (w : Bit) : Equiv.Perm Point where
  toFun p := (p.1 + q.1, p.2 + dot q.2 p.1 + w)
  invFun p := (p.1 - q.1, p.2 - dot q.2 (p.1 - q.1) - w)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> (try simp)
    abel
  right_inv p := by
    apply Prod.ext <;> dsimp <;> (try simp)
    abel

theorem perm_apply (q : Q) (w : Bit) (p : Point) :
    perm q w p = (p.1 + q.1, p.2 + (q.2.1 * p.1.1 + q.2.2 * p.1.2) + w) := rfl

@[simp] theorem perm_zero : perm 0 0 = 1 := by
  ext p <;> simp [perm_apply]

theorem perm_mul (a b : Q) (w z : Bit) :
    perm a w * perm b z = perm (a + b) (w + z + dot a.2 b.1) := by
  ext p <;> simp [Equiv.Perm.mul_apply, perm_apply, dot] <;> ring

private theorem parameters_eq {a b : Q} {w z : Bit} (he : perm a w = perm b z) :
    a = b ∧ w = z := by
  have h₀ := DFunLike.congr_fun (f := perm a w) (g := perm b z) he (0 : Point)
  have h₁ := DFunLike.congr_fun (f := perm a w) (g := perm b z) he (((1, 0), 0) : Point)
  have h₂ := DFunLike.congr_fun (f := perm a w) (g := perm b z) he (((0, 1), 0) : Point)
  simp [perm_apply] at h₀ h₁ h₂
  exact ⟨Prod.ext h₀.1 (Prod.ext (add_right_cancel (h₀.2 ▸ h₁.2))
    (add_right_cancel (h₀.2 ▸ h₂.2))), h₀.2⟩

/-- The degree-eight extraspecial action, as an actual subgroup of permutations. -/
def block : Subgroup (Equiv.Perm Point) where
  carrier := {g | ∃ q w, perm q w = g}
  one_mem' := ⟨0, 0, perm_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, w, rfl⟩ ⟨b, z, rfl⟩
    exact ⟨_, _, (perm_mul a b w z).symm⟩
  inv_mem' := by
    rintro _ ⟨a, w, rfl⟩
    refine ⟨-a, -w - dot a.2 (-a).1, ?_⟩
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [perm_mul, add_neg_cancel, show w + (-w - dot a.2 (-a).1) + dot a.2 (-a).1 = 0
      by abel, perm_zero]

theorem mem_block_iff {g : Equiv.Perm Point} :
    g ∈ block ↔ ∃ q w, perm q w = g := Iff.rfl

def element (q : Q) (w : Bit) : block := ⟨perm q w, q, w, rfl⟩

theorem element_mul (a b : Q) (w z : Bit) :
    element a w * element b z = element (a + b) (w + z + dot a.2 b.1) :=
  Subtype.ext (perm_mul _ _ _ _)

/-- Each shear has a unique binary translation, linear form and constant. -/
noncomputable def coordinates : (Q × Bit) ≃ block := Equiv.ofBijective
  (fun p => element p.1 p.2) ⟨by
    rintro ⟨a,w⟩ ⟨b,z⟩ h
    obtain ⟨rfl,rfl⟩ := parameters_eq (congrArg Subtype.val h)
    rfl, by
    rintro ⟨g,a,w,rfl⟩
    exact ⟨(a,w), rfl⟩⟩

@[simp] theorem coordinates_element (a : Q) (w : Bit) :
    coordinates.symm (element a w) = (a, w) := coordinates.symm_apply_apply (a, w)

theorem card_block : Nat.card block = 32 := by
  rw [← Nat.card_congr coordinates, Nat.card_eq_fintype_card]
  decide

/-- The element which interchanges the two points of every pair. -/
def flip : Equiv.Perm Point := perm 0 1

theorem flip_apply (p : Point) : flip p = (p.1, p.2 + 1) := by simp [flip, perm_apply]

theorem flip_mem : flip ∈ block := ⟨0, 1, rfl⟩

theorem flip_ne_one : flip ≠ 1 := by
  intro h
  exact one_ne_zero ((parameters_eq (h.trans perm_zero.symm)).2)

theorem flip_commute_of_mem {g : Equiv.Perm Point} (hg : g ∈ block) : Commute flip g := by
  obtain ⟨a, w, rfl⟩ := hg
  simp [Commute, SemiconjBy, flip, perm_mul, dot, add_comm]

theorem central_eq_one_or_flip {g : Equiv.Perm Point} (hg : g ∈ block)
    (hc : ∀ h ∈ block, Commute g h) : g = 1 ∨ g = flip := by
  obtain ⟨a, w, rfl⟩ := hg
  have hcentral : ∀ b : Q, dot a.2 b.1 = dot b.2 a.1 := by
    intro b
    have h := (hc (perm b 0) ⟨b, 0, rfl⟩).eq
    rw [perm_mul, perm_mul] at h
    simpa using (parameters_eq h).2
  have htest : ∀ x : Q, (∀ b : Q, dot x.2 b.1 = dot b.2 x.1) ↔ x = 0 := by decide
  obtain rfl := (htest a).1 hcentral
  have hw : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases hw w with rfl | rfl
  · exact Or.inl perm_zero
  · exact Or.inr rfl

/-- The four coordinates of the binary quotient, in translation and shear order. -/
def vector (a : Q) : Fin 4 → Bit := ![a.1.1, a.1.2, a.2.1, a.2.2]

theorem vector_surjective : Function.Surjective vector := by
  intro v
  use ((v 0, v 1), (v 2, v 3))
  funext i
  fin_cases i <;> rfl

/-- Forgetting the constant of the shear gives its four-dimensional binary quotient. -/
noncomputable def quotient : block →* Multiplicative (Fin 4 → Bit) where
  toFun g := Multiplicative.ofAdd (vector (coordinates.symm g).1)
  map_one' := by
    have h1 : (1 : block) = element 0 0 := Subtype.ext perm_zero.symm
    rw [h1, coordinates_element]
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl
  map_mul' g h := by
    obtain ⟨⟨a, w⟩, rfl⟩ := coordinates.surjective g
    obtain ⟨⟨b, z⟩, rfl⟩ := coordinates.surjective h
    change Multiplicative.ofAdd (vector (coordinates.symm (element a w * element b z)).1) =
      Multiplicative.ofAdd (vector (coordinates.symm (element a w)).1) *
        Multiplicative.ofAdd (vector (coordinates.symm (element b z)).1)
    rw [element_mul, coordinates_element, coordinates_element, coordinates_element]
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl

@[simp] theorem quotient_element (a : Q) (w : Bit) :
    quotient (element a w) = Multiplicative.ofAdd (vector a) := by
  change Multiplicative.ofAdd (vector (coordinates.symm (element a w)).1) = _
  rw [coordinates_element]

theorem quotient_surjective : Function.Surjective quotient := by
  intro v
  obtain ⟨a, ha⟩ := vector_surjective v.toAdd
  exact ⟨element a 0, (quotient_element a 0).trans (congrArg Multiplicative.ofAdd ha)⟩

/-- The two possible constants form the center, which is precisely what the
binary quotient forgets. -/
theorem quotient_ker_eq_center : quotient.ker = Subgroup.center block := by
  ext g
  obtain ⟨⟨a,w⟩, rfl⟩ := coordinates.surjective g
  change element a w ∈ quotient.ker ↔ _
  rw [MonoidHom.mem_ker, quotient_element, Subgroup.mem_center_iff]
  constructor
  · intro h
    have hvec : vector a = 0 := congrArg Multiplicative.toAdd h
    have ha : a = 0 := Prod.ext (Prod.ext (congrFun hvec 0) (congrFun hvec 1))
      (Prod.ext (congrFun hvec 2) (congrFun hvec 3))
    subst a
    rintro ⟨g,b,z,rfl⟩
    apply Subtype.ext
    change perm b z * perm 0 w = perm 0 w * perm b z
    simp [perm_mul, dot, add_comm]
  · intro h
    have hc : ∀ g ∈ block, Commute (perm a w) g := by
      intro g hg
      exact (congrArg Subtype.val (h ⟨g, hg⟩)).symm
    rcases central_eq_one_or_flip (element a w).2 hc with hone | hflip
    · obtain rfl := (parameters_eq (hone.trans perm_zero.symm)).1
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl
    · obtain rfl := (parameters_eq hflip).1
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl

theorem block_transitive (x y : Point) : ∃ g : block, g.1 x = y := by
  refine ⟨element (y.1 - x.1, 0) (y.2 - x.2), ?_⟩
  change perm _ _ _ = _
  simp [perm_apply]

/-- The last coordinate distinguishes consecutive labels within each of the four pairs. -/
def label : Point ≃ Fin 8 :=
  ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

theorem label_flip : label.permCongrHom flip = octetFlip := by
  ext i
  fin_cases i <;> decide

/-- The extraspecial action on the eight standard labels. -/
def finBlock : Subgroup (Equiv.Perm (Fin 8)) := block.map label.permCongrHom.toMonoidHom

def relabel : block ≃* finBlock := label.permCongrHom.subgroupMap block

noncomputable def finQuotient : finBlock →* Multiplicative (Fin 4 → Bit) :=
  quotient.comp relabel.symm.toMonoidHom

theorem finQuotient_surjective : Function.Surjective finQuotient :=
  quotient_surjective.comp relabel.symm.surjective

theorem card_finQuotient_ker : Nat.card finQuotient.ker = 2 := by
  have hcard := finQuotient.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr finQuotient_surjective,
    Subgroup.card_top, ← Nat.card_congr relabel.toEquiv, card_block] at hcard
  have hdim : Nat.card (Multiplicative (Fin 4 → Bit)) = 16 := by
    change Nat.card (Fin 4 → Bit) = _
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hdim] at hcard
  omega

theorem finBlock_transitive (x y : Fin 8) : ∃ g : finBlock, g.1 x = y := by
  obtain ⟨g, h⟩ := block_transitive (label.symm x) (label.symm y)
  exact ⟨relabel g, (congrArg label h).trans (label.apply_symm_apply y)⟩

end Erdos1162.ExtraspecialBlock
