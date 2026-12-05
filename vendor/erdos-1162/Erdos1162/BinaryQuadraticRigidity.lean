module

public import Erdos1162.AlgebraicNormalForm
public import Erdos1162.LeadingMonomials
public import Erdos1162.BinaryLeadingWidth
public import Mathlib.Order.Antichain
import Mathlib.Tactic

/-!
# Quadratic rigidity of stable modules needing six seeds

Orders the sixteen Boolean masks by degree and compares their supports by inclusion (`Below`), and
shows that a downward-closed family with at least six maximal supports consists exactly of the masks
of degree at most two (`quadratic_labels_of_large_maxima`). For a stable binary function subspace in
injective linear coordinates, suppose each vector's translate span realizes every support below its
leading support. If five vectors and their translates cannot generate the subspace, it equals the
pullback of the quadratic rows (`quadratic_eq_of_not_generated_five`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.BinaryQuadraticRigidity

open AlgebraicNormalForm (digitSet)

/-- Boolean masks listed first by degree and then by increasing mask. -/
def gradedMask : Fin 16 ≃ Fin 16 where
  toFun := ![0,1,2,4,8,3,5,6,9,10,12,7,11,13,14,15]
  invFun := ![0,1,2,5,3,6,7,11,4,8,9,12,10,13,14,15]
  left_inv := by decide
  right_inv := by decide

/-- Inclusion of supports on the graded coefficient labels. -/
def Below (a b : Fin 16) : Prop := digitSet (gradedMask a) ⊆ digitSet (gradedMask b)

instance (a b : Fin 16) : Decidable (Below a b) := by
  unfold Below
  infer_instance

theorem le_of_below : ∀ a b : Fin 16, Below a b → a ≤ b := by decide +kernel

private theorem below_trans {a b c : Fin 16} (h₁ : Below a b) (h₂ : Below b c) : Below a c :=
  h₁.trans h₂

private def middle : Finset (Fin 16) := Finset.univ.filter (fun a => 5 ≤ a.val ∧ a.val < 11)

private def threeChains : Fin 8 → Fin 3 := ![0,0,1,0,2,2,1,0]

private def eraseBit (i n : ℕ) : Fin 8 :=
  Fin.ofNat 8 (n % (2^i) + (n / 2^(i+1)) * 2^i)

/-- Away from a singleton, remove its bit. Away from a triple, first take
complements. The empty and full supports have no incomparable labels. -/
private def offMiddleChain (a b : Fin 16) : Fin 3 :=
  threeChains (if a.val < 5 then eraseBit (a.val-1) (gradedMask b).val
    else eraseBit (14-a.val) (15-(gradedMask b).val))

private theorem off_middle_comparable : ∀ a b c : Fin 16,
    a ∉ middle → ¬ Below a b → ¬ Below b a → ¬ Below a c → ¬ Below c a →
    offMiddleChain a b = offMiddleChain a c → Below b c ∨ Below c b := by
  decide +kernel

private theorem middle_card : middle.card = 6 := by decide +kernel

private theorem exists_middle_above : ∀ a : Fin 16, a.val < 11 → ∃ b ∈ middle, Below a b := by
  decide +kernel

private theorem card_le_four_of_off_middle (s : Finset (Fin 16))
    (hs : IsAntichain Below (s : Set (Fin 16))) {a : Fin 16} (ha : a ∈ s) (hm : a ∉ middle) :
    s.card ≤ 4 := by
  have hinj : Set.InjOn (offMiddleChain a) (s.erase a : Set (Fin 16)) := by
    intro b hb c hc hcolour
    by_contra hne
    have hb' : b ≠ a ∧ b ∈ s := Finset.mem_erase.mp hb
    have hc' : c ≠ a ∧ c ∈ s := Finset.mem_erase.mp hc
    rcases off_middle_comparable a b c hm (hs ha hb'.2 hb'.1.symm) (hs hb'.2 ha hb'.1)
      (hs ha hc'.2 hc'.1.symm) (hs hc'.2 ha hc'.1) hcolour with hbc | hcb
    · exact hs hb'.2 hc'.2 hne hbc
    · exact hs hc'.2 hb'.2 (Ne.symm (show b ≠ c from hne)) hcb
  have hcard : (s.erase a).card ≤ 3 := by
    calc
      (s.erase a).card = ((s.erase a).image (offMiddleChain a)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ 3 := by simpa only [Fintype.card_fin] using
        Finset.card_le_univ ((s.erase a).image (offMiddleChain a))
  rw [Finset.card_erase_of_mem ha] at hcard
  omega

/-- Every six-element antichain of four Boolean variables is the set of
quadratic monomials. -/
private theorem degree_two_of_large_antichain (s : Finset (Fin 16))
    (hs : IsAntichain Below (s : Set (Fin 16))) (hcard : 6 ≤ s.card) : s = middle := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    by_contra hbad
    have h := card_le_four_of_off_middle s hs ha hbad
    omega
  · simpa only [middle_card] using hcard

/-- The labels with no strictly larger support among the available labels. -/
def maximalLabels (s : Finset (Fin 16)) : Finset (Fin 16) :=
  s.filter fun a => ∀ b ∈ s, Below a b → b = a

theorem maximalLabels_antichain (s : Finset (Fin 16)) :
    IsAntichain Below (maximalLabels s : Set (Fin 16)) := by
  intro a ha b hb hne hab
  exact hne.symm ((Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1 hab)

/-- Every available label is below a maximal available label. -/
theorem exists_maximal_above (s : Finset (Fin 16)) {a : Fin 16} (ha : a ∈ s) :
    ∃ b ∈ maximalLabels s, Below a b := by
  let t := s.filter (Below a)
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, Finset.Subset.rfl⟩⟩
  let b := t.max' ht
  have hb : b ∈ s ∧ Below a b := Finset.mem_filter.mp (Finset.max'_mem t ht)
  refine ⟨b, Finset.mem_filter.mpr ⟨hb.1, ?_⟩, hb.2⟩
  intro c hc hbc
  have hct : c ∈ t := Finset.mem_filter.mpr ⟨hc, below_trans hb.2 hbc⟩
  exact le_antisymm (t.le_max' c hct) (le_of_below b c hbc)

/-- A downward-closed family with at least six maximal supports consists
of exactly the Boolean monomials of degree at most two. -/
theorem quadratic_labels_of_large_maxima (s : Finset (Fin 16))
    (hdown : ∀ a ∈ s, ∀ b, Below b a → b ∈ s) (hcard : 6 ≤ (maximalLabels s).card) :
    s = Finset.univ.filter (fun a => a.val < 11) := by
  have hm := degree_two_of_large_antichain _ (maximalLabels_antichain s) hcard
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_maximal_above s ha
    have hbl : b.val < 11 := (Finset.mem_filter.mp (show b ∈ middle from hm ▸ hb)).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (le_of_below a b hab) hbl⟩
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_middle_above a (Finset.mem_filter.mp ha).2
    have hbs := (Finset.mem_filter.mp (show b ∈ maximalLabels s from hm.symm ▸ hb)).1
    exact hdown b hbs a hab

/-- Coefficient rows whose monomials all have degree at most two. -/
def quadraticRows : Submodule (ZMod 2) (Fin 16 → ZMod 2) where
  carrier := {v | ∀ a : Fin 16, 11 ≤ a.val → v a = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv a ha
    change u a + v a = 0
    rw [hu a ha, hv a ha, add_zero]
  smul_mem' := by
    intro c v hv a ha
    change c * v a = 0
    rw [hv a ha, mul_zero]

open BinaryPermutationGeneration

/-- A translation-stable kernel of generator number six is precisely the
quadratic functions once support inclusion can be realized by differences. -/
theorem quadratic_eq_of_not_generated_five {G I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, Below b a → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b)
    (hgen : ¬ Generated G M 5) : M = quadraticRows.comap C := by
  classical
  let s := Finset.univ.filter (fun a : Fin 16 => ∃ v : M, IsLeadingCoordinate C v.val a)
  have hs (a : Fin 16) : a ∈ s ↔ ∃ v : M, IsLeadingCoordinate C v.val a := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdown : ∀ a ∈ s, ∀ b, Below b a → b ∈ s := by
    intro a ha b hab
    obtain ⟨v, hv⟩ := (hs a).mp ha
    obtain ⟨w, hw, hwlead⟩ := hstep v.val v.property a b hab hv
    have hspan : translateSpan G v.val ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact hM g _ v.property
    exact (hs b).mpr ⟨⟨w, hspan hw⟩, hwlead⟩
  have hcard : 6 ≤ (maximalLabels s).card := by
    by_contra! hlt
    apply hgen
    let e : Fin (maximalLabels s).card ≃ ↥(maximalLabels s) := (Finset.equivFinOfCardEq rfl).symm
    have hex (i : Fin (maximalLabels s).card) : ∃ v : M, IsLeadingCoordinate C v.val (e i).val :=
      (hs (e i).val).mp ((Finset.mem_filter.mp (e i).property).1)
    let seed (i : Fin (maximalLabels s).card) := (hex i).choose
    apply Generated.mono hM (show (maximalLabels s).card ≤ 5 by omega)
    apply generated_of_leading_seeds G M hM C hC seed
    intro v hv a ha
    obtain ⟨b, hb, hab⟩ := exists_maximal_above s ((hs a).mpr ⟨⟨v, hv⟩, ha⟩)
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    have hseed : IsLeadingCoordinate C (seed i).val (e i).val := (hex i).choose_spec
    rw [hi] at hseed
    exact ⟨i, hstep (seed i).val (seed i).property b a hab hseed⟩
  have hquad := quadratic_labels_of_large_maxima s hdown hcard
  have hlow (b : Fin 16) : b ∈ s ↔ b.val < 11 := by
    rw [hquad]
    simp
  have hle : M ≤ quadraticRows.comap C := by
    intro v hv a ha
    by_contra hn
    have hvzero : v ≠ 0 := fun h => hn (by simp [h])
    obtain ⟨b, hb⟩ := (existsUnique_isLeadingCoordinate_of_injective (C := C) hC hvzero).exists
    have hbsmall := (hlow b).mp ((hs b).mpr ⟨⟨v, hv⟩, hb⟩)
    have hab : a.val ≤ b.val := le_of_not_gt (fun h => hn (hb.2 h))
    omega
  refine le_antisymm hle ?_
  have hlift : ∀ n : ℕ, ∀ v ∈ quadraticRows.comap C, ∀ a : Fin 16,
      a.val = n → IsLeadingCoordinate C v a → v ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv a ha hlead
      have hsmall : a.val < 11 := lt_of_not_ge (fun h => hlead.1 (hv a h))
      obtain ⟨u, hu⟩ := (hs a).mp ((hlow a).mpr hsmall)
      let c := C v a / C u.val a
      let z := v - c • u.val
      have hzQ : z ∈ quadraticRows.comap C := (quadraticRows.comap C).sub_mem hv
        ((quadraticRows.comap C).smul_mem c (hle u.property))
      have hzM : z ∈ M := by
        by_cases hz : z = 0
        · rw [hz]
          exact M.zero_mem
        · obtain ⟨b, hb, hblead⟩ := hu.exists_lt_isLeadingCoordinate_sub_smul hC hlead hz
          change b.val < a.val at hb
          exact ih b.val (ha ▸ hb) z hzQ b rfl hblead
      simpa only [z, sub_add_cancel] using M.add_mem hzM (M.smul_mem c u.property)
  intro v hv
  by_cases hz : v = 0
  · rw [hz]
    exact M.zero_mem
  · obtain ⟨a, ha⟩ := (existsUnique_isLeadingCoordinate_of_injective (C := C) hC hz).exists
    exact hlift a.val v hv a rfl ha

end Erdos1162.BinaryQuadraticRigidity
