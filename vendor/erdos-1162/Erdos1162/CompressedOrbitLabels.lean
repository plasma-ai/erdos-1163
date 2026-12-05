module

public import Erdos1162.ActiveOrbitCoordinates
public import Erdos1162.NilpotentLabelRecovery
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Compressed labels for active orbit coordinates

`permHom` acts on the numbered points of nonsingleton fibres, and `label` encodes each such point by
its active label and each singleton by zero. The labels are injective within each fibre, are
equivariant and cover every active label. For an equivariant product grid on `b` points with
`K ≃* P × O`, `factorLabelChartOfOrbitGrid` constructs a chart for the compressed factor images when
the number of grid indices and the combined number of active coordinates in the two factors are each
at most `b`.
-/

@[expose] public section

noncomputable section

open Equiv

namespace Erdos1162

namespace ActiveOrbitCoordinates

variable {I : Type} (F : I → Type) [Finite I] [∀ i, Finite (F i)]

/-- Apply one factor on each retained fibre without moving its index. -/
def fiberPermutation {G : Type} [Group G] [∀ i, MulAction G (F i)] (g : G) :
    Perm (ActiveOrbitCoordinates F) where
  toFun q := ⟨q.1,g • q.2⟩
  invFun q := ⟨q.1,g⁻¹ • q.2⟩
  left_inv := by
    rintro ⟨i,x⟩
    change (⟨i,g⁻¹ • g • x⟩ : ActiveOrbitCoordinates F) = ⟨i,x⟩
    rw [inv_smul_smul]
  right_inv := by
    rintro ⟨i,x⟩
    change (⟨i,g • g⁻¹ • x⟩ : ActiveOrbitCoordinates F) = ⟨i,x⟩
    rw [smul_inv_smul]

/-- Compress the disjoint union of nonsingleton coordinate fibres.
Every factor permutation preserves its orbit index. -/
def permHom (G : Type) [Group G] [∀ i, MulAction G (F i)] :
    G →* Perm (Fin (Nat.card (ActiveOrbitCoordinates F))) :=
  let f : G →* Perm (ActiveOrbitCoordinates F) :=
    { toFun := fiberPermutation F
      map_one' := by
        apply Equiv.ext
        rintro ⟨i,x⟩
        change (⟨i,(1:G) • x⟩ : ActiveOrbitCoordinates F) = ⟨i,x⟩
        rw [one_smul]
      map_mul' := by
        intro g h
        apply Equiv.ext
        rintro ⟨i,x⟩
        change (⟨i,(g*h) • x⟩ : ActiveOrbitCoordinates F) = ⟨i,g • h • x⟩
        rw [mul_smul] }
  (Finite.equivFin _).permCongrHom.toMonoidHom.comp f

/-- A nonsingleton coordinate is encoded by a distinct active label.
A singleton coordinate uses zero. -/
def label {b : ℕ} (h : Nat.card (ActiveOrbitCoordinates F) ≤ b) (i : I) (x : F i) : Fin (b+1) :=
  if hi : 1 < Nat.card (F i) then factorLabelEmbedding h
    (Finite.equivFin (ActiveOrbitCoordinates F) ⟨⟨i,hi⟩,x⟩)
  else 0

theorem label_injective {b : ℕ} (h : Nat.card (ActiveOrbitCoordinates F) ≤ b) (i : I) :
    Function.Injective (label F h i) := by
  intro x y hxy
  by_cases hi : 1 < Nat.card (F i)
  · have hσ : (⟨⟨i,hi⟩,x⟩ : ActiveOrbitCoordinates F) = ⟨⟨i,hi⟩,y⟩ :=
      (Finite.equivFin (ActiveOrbitCoordinates F)).injective ((factorLabelEmbedding h).injective
        (by simpa only [label,dite_eq_left hi] using hxy))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hσ).2
  · let : Subsingleton (F i) := Finite.card_le_one_iff_subsingleton.mp (Nat.not_lt.mp hi)
    exact Subsingleton.elim x y

theorem label_smul {G : Type} [Group G] [∀ i, MulAction G (F i)] {b : ℕ}
    (h : Nat.card (ActiveOrbitCoordinates F) ≤ b) (g : G) (i : I) (x : F i) :
    label F h i (g • x) =
      (permHom F G g).viaEmbedding (factorLabelEmbedding h) (label F h i x) := by
  by_cases hi : 1 < Nat.card (F i)
  · simp only [label,dite_eq_left hi,Perm.viaEmbedding_apply]
    congr 1
    change _ = (Finite.equivFin (ActiveOrbitCoordinates F))
      (fiberPermutation F g ((Finite.equivFin (ActiveOrbitCoordinates F)).symm
        (Finite.equivFin (ActiveOrbitCoordinates F) ⟨⟨i,hi⟩,x⟩)))
    rw [Equiv.symm_apply_apply]
    rfl
  · simp only [label,dite_eq_right hi,factorLabel_zero_fixed]

/-- Every active label comes from one of its original coordinate fibres. -/
theorem label_covers {b : ℕ} (h : Nat.card (ActiveOrbitCoordinates F) ≤ b)
    (k : Fin (Nat.card (ActiveOrbitCoordinates F))) :
    ∃ (i : I) (x : F i), label F h i x = factorLabelEmbedding h k := by
  let q := (Finite.equivFin (ActiveOrbitCoordinates F)).symm k
  refine ⟨q.1.val,q.2,?_⟩
  rw [label,dite_eq_left q.1.property]
  change factorLabelEmbedding h (Finite.equivFin (ActiveOrbitCoordinates F) q) =
    factorLabelEmbedding h k
  simp only [q,Equiv.apply_symm_apply]

end ActiveOrbitCoordinates

section Chart

open ActiveOrbitCoordinates

variable {b : ℕ} {K : Subgroup (Perm (Fin b))} {P O I : Type}
    [Group P] [Group O] [Finite I] (L R : I → Type)
    [∀ i, Finite (L i)] [∀ i, Finite (R i)]
    [∀ i, MulAction P (L i)] [∀ i, MulAction O (R i)]

/-- Compress the equivariant product grid and retain the two global
factor images. The theorem is uniform in the finite orbit index. -/
def factorLabelChartOfOrbitGrid (split : K ≃* P × O) (grid : Fin b ≃ Σ i, L i × R i)
    (hI : Nat.card I ≤ b)
    (h : Nat.card (ActiveOrbitCoordinates L)+Nat.card (ActiveOrbitCoordinates R) ≤ b)
    (hgrid : ∀ g : K, ∀ x : Fin b,
      grid (g.val x) =
        ⟨(grid x).1,((split g).1 • (grid x).2.1,(split g).2 • (grid x).2.2)⟩) :
    FactorLabelChart K (permHom L P).range (permHom R O).range h := by
  let hL : Nat.card (ActiveOrbitCoordinates L) ≤ b := by omega
  let hR : Nat.card (ActiveOrbitCoordinates R) ≤ b := by omega
  let encodeGrid (q : Σ i, L i × R i) : Fin (b+1) × Fin (b+1) × Fin (b+1) :=
    (factorLabelEmbedding hI (Finite.equivFin I q.1),
      label L hL q.1 q.2.1,label R hR q.1 q.2.2)
  let enc (x : Fin b) := encodeGrid (grid x)
  refine FactorLabelChart.ofSplit split (permHom L P).rangeRestrict (permHom R O).rangeRestrict
    (permHom L P).rangeRestrict_surjective (permHom R O).rangeRestrict_surjective enc ?_ ?_
  · intro x y he
    apply grid.injective
    change encodeGrid (grid x) = encodeGrid (grid y) at he
    generalize grid x = q at he ⊢
    generalize grid y = q' at he ⊢
    rcases q with ⟨i,l,r⟩
    rcases q' with ⟨j,l',r'⟩
    change (factorLabelEmbedding hI (Finite.equivFin I i),label L hL i l,label R hR i r) =
      (factorLabelEmbedding hI (Finite.equivFin I j),label L hL j l',label R hR j r') at he
    have hi := (Finite.equivFin I).injective ((factorLabelEmbedding hI).injective (congrArg Prod.fst he))
    subst j
    have hl := label_injective L hL i (congrArg (fun z => z.2.1) he)
    have hr := label_injective R hR i (congrArg (fun z => z.2.2) he)
    subst l'
    subst r'
    rfl
  · intro g x
    dsimp only [enc,encodeGrid,moveFactorLabel]
    rw [hgrid g x]
    exact Prod.ext rfl (Prod.ext
      (label_smul L hL (split g).1 (grid x).1 (grid x).2.1)
      (label_smul R hR (split g).2 (grid x).1 (grid x).2.2))

end Chart

end Erdos1162
