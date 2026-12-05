module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.Ring

/-!
# Recovery of subgroups from factor labels

Defines the assignments `FactorLabels b` (an orbit label and two component labels per point), the
label action `moveFactorLabel`, and `FactorLabelChart`, in which two compressed images `B ≤ S_a` and
`O ≤ S_d` act globally on the labels. `mem_iff` and `subgroup_eq` show that the chart recovers the
original subgroup, and `subgroup_count_le_factor_labels` bounds a charted family by `(b+1)^(3b)`
times the convolution of the compressed counts over `a + d ≤ b`.
-/

@[expose] public section

open Equiv
open scoped BigOperators

namespace Erdos1162

/-- The orbit label and the two global component labels of each original point. -/
abbrev FactorLabels (b : ℕ) := Fin b → Fin (b+1) × Fin (b+1) × Fin (b+1)

/-- The active labels use positive values and leave zero for a singleton coordinate. -/
def factorLabelEmbedding {a b : ℕ} (h : a ≤ b) : Fin a ↪ Fin (b+1) :=
  (Fin.castLEEmb h).trans (Fin.succEmb b)

theorem factorLabel_zero_fixed {a b : ℕ} (h : a ≤ b) (p : Perm (Fin a)) :
    p.viaEmbedding (factorLabelEmbedding h) 0 = 0 := by
  apply Perm.viaEmbedding_apply_of_notMem
  rintro ⟨x,hx⟩
  have hv := congrArg Fin.val hx
  change x.val+1 = 0 at hv
  omega

/-- Extend each compressed action to the label alphabet and preserve the orbit label. -/
noncomputable def moveFactorLabel {b a d : ℕ} (h : a+d ≤ b)
    (p : Perm (Fin a)) (o : Perm (Fin d)) (z : Fin (b+1) × Fin (b+1) × Fin (b+1)) :
    Fin (b+1) × Fin (b+1) × Fin (b+1) :=
  (z.1,p.viaEmbedding (factorLabelEmbedding (by omega : a ≤ b)) z.2.1,
    o.viaEmbedding (factorLabelEmbedding (by omega : d ≤ b)) z.2.2)

/-- The two component images act globally. Surjectivity realizes one pair
of component permutations simultaneously on every orbit. -/
structure FactorLabelChart {b a d : ℕ} (K : Subgroup (Perm (Fin b)))
    (B : Subgroup (Perm (Fin a))) (O : Subgroup (Perm (Fin d))) (h : a+d ≤ b) where
  labels : FactorLabels b
  labels_injective : Function.Injective labels
  pair : K →* B × O
  pair_surjective : Function.Surjective pair
  equivariant (g : K) (x : Fin b) :
    labels (g.val x) = moveFactorLabel h (pair g).1.val (pair g).2.val (labels x)

namespace FactorLabelChart

variable {b a d : ℕ} {K : Subgroup (Perm (Fin b))} {B : Subgroup (Perm (Fin a))}
    {O : Subgroup (Perm (Fin d))} {h : a+d ≤ b}

/-- Independent images of the two actual direct factors give a simultaneous lift. -/
def ofSplit {P Q : Type*} [Group P] [Group Q] (split : K ≃* P × Q)
    (p : P →* B) (o : Q →* O) (hp : Function.Surjective p) (ho : Function.Surjective o)
    (labels : FactorLabels b) (hlabels : Function.Injective labels)
    (hequiv : ∀ g : K, ∀ x : Fin b, labels (g.val x) =
      moveFactorLabel h (p (split g).1).val (o (split g).2).val (labels x)) :
    FactorLabelChart K B O h where
  labels := labels
  labels_injective := hlabels
  pair := (p.prodMap o).comp split.toMonoidHom
  pair_surjective := (Function.Surjective.prodMap hp ho).comp split.surjective
  equivariant := hequiv

/-- A single pair of global permutations recovers membership in the original subgroup. -/
theorem mem_iff (C : FactorLabelChart K B O h) (f : Perm (Fin b)) : f ∈ K ↔
    ∃ (p : B) (o : O), ∀ x, C.labels (f x) = moveFactorLabel h p.val o.val (C.labels x) := by
  let labelAction (g : Perm (Fin b)) : FactorLabels b := C.labels ∘ ⇑g
  let factorAction (z : B × O) : FactorLabels b :=
    moveFactorLabel h z.1.val z.2.val ∘ C.labels
  have hequiv : labelAction ∘ (Subtype.val : K → Perm (Fin b)) = factorAction ∘ C.pair :=
    funext fun g => funext (C.equivariant g)
  have hrange : Set.range (labelAction ∘ (Subtype.val : K → Perm (Fin b))) =
      Set.range factorAction := by
    rw [hequiv,C.pair_surjective.range_comp]
  constructor
  · intro hf
    have hl : labelAction f ∈ Set.range (labelAction ∘ (Subtype.val : K → Perm (Fin b))) :=
      ⟨⟨f,hf⟩,rfl⟩
    rw [hrange] at hl
    obtain ⟨⟨p,o⟩,hp⟩ := hl
    exact ⟨p,o,congrFun hp.symm⟩
  · rintro ⟨p,o,hf⟩
    have hl : labelAction f ∈ Set.range factorAction := ⟨(p,o),(funext hf).symm⟩
    rw [← hrange] at hl
    obtain ⟨g,hg⟩ := hl
    have hi : Function.Injective labelAction :=
      C.labels_injective.comp_left.comp Equiv.coe_fn_injective
    exact hi hg ▸ g.property

/-- Equality of the two compressed images and the label assignment determines the source. -/
theorem subgroup_eq {L : Subgroup (Perm (Fin b))} (C : FactorLabelChart K B O h)
    (D : FactorLabelChart L B O h) (he : C.labels = D.labels) : K = L := by
  ext f
  rw [C.mem_iff f,D.mem_iff f,he]

end FactorLabelChart

theorem factorLabels_card (b : ℕ) : Nat.card (FactorLabels b) = (b+1)^(3*b) := by
  let coordinates : (Fin (b+1) × Fin (b+1) × Fin (b+1)) ≃ (Fin 3 → Fin (b+1)) :=
    (Equiv.prodCongr (Equiv.refl _) (piFinTwoEquiv (fun _ => Fin (b+1))).symm).trans
      (Fin.consEquiv (fun _ => Fin (b+1)))
  let slots : FactorLabels b ≃ (Fin b × Fin 3 → Fin (b+1)) :=
    (Equiv.arrowCongr (Equiv.refl _) coordinates).trans (Equiv.curry _ _ _).symm
  rw [Nat.card_congr slots]
  simp only [Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.mul_comm b 3]

/-- Given certified charts on the two compressed degrees, the original-label overhead
gives the physical convolution needed by the bounded nilpotent count. -/
theorem subgroup_count_le_factor_labels (b : ℕ) (S : Subgroup (Perm (Fin b)) → Prop)
    (B O : (d : ℕ) → Subgroup (Perm (Fin d)) → Prop)
    (charts : ∀ K, S K → ∃ (a d : ℕ) (h : a+d ≤ b)
      (P : Subgroup (Perm (Fin a))) (Q : Subgroup (Perm (Fin d))),
      B a P ∧ O d Q ∧ Nonempty (FactorLabelChart K P Q h)) :
    Nat.card {K // S K} ≤ (b+1)^(3*b) *
      ∑ z ∈ (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun z => z.1+z.2 ≤ b),
        Nat.card {P // B z.1 P} * Nat.card {Q // O z.2 Q} := by
  classical
  let D := (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun z => z.1+z.2 ≤ b)
  let T := Σ z : D, {P // B z.val.1 P} × {Q // O z.val.2 Q}
  have budget (z : T) : z.1.val.1+z.1.val.2 ≤ b := (Finset.mem_filter.mp z.1.property).2
  have existsCode (K : {K // S K}) : ∃ z : T,
      Nonempty (FactorLabelChart K.val z.2.1.val z.2.2.val (budget z)) := by
    obtain ⟨a,d,h,P,Q,hP,hQ,C⟩ := charts K.val K.property
    have hd : (a,d) ∈ D := by
      simp only [D,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact ⟨⟨by omega,by omega⟩,h⟩
    exact ⟨⟨⟨(a,d),hd⟩,⟨P,hP⟩,⟨Q,hQ⟩⟩,C⟩
  choose target chart using existsCode
  let code (K : {K // S K}) : T × FactorLabels b := (target K,(chart K).some.labels)
  have recover {K L : {K // S K}} {z w : T}
      (C : FactorLabelChart K.val z.2.1.val z.2.2.val (budget z))
      (C' : FactorLabelChart L.val w.2.1.val w.2.2.val (budget w))
      (he : (z,C.labels) = (w,C'.labels)) : K = L := by
    have hz : z = w := congrArg Prod.fst he
    subst w
    exact Subtype.ext (C.subgroup_eq C' (congrArg Prod.snd he))
  have hi : Function.Injective code := fun K L he => recover (chart K).some (chart L).some he
  have hc := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod,factorLabels_card,Nat.mul_comm] at hc
  apply hc.trans_eq
  congr 1
  change Nat.card T = ∑ z ∈ D, Nat.card {P // B z.1 P} * Nat.card {Q // O z.2 Q}
  rw [Nat.card_sigma,Finset.univ_eq_attach]
  simp_rw [Nat.card_prod]
  exact Finset.sum_attach D (fun z => Nat.card {P // B z.1 P} * Nat.card {Q // O z.2 Q})

/-- info: 'Erdos1162.subgroup_count_le_factor_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subgroup_count_le_factor_labels

end Erdos1162
