module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/-!
# Subgroup census by index-two adjunction

For a finite group, `valid rows` checks that a family of finite sets contains `{1}` and is closed
under every index-two adjunction `N ∪ gN` with `g ∉ N`, `g² ∈ N` and `g` normalizing `N`. For a
2-group the member set of every subgroup then lies in the family (`complete_of_local`, `complete`).
`relIndex_le_of_distinct_words` shows that `D ≤ N` has index at most 8 in `N` when it contains the
letters of `k` words with distinct products and `|N| ≤ 8k`.
-/

@[expose] public section

namespace Erdos1162.IndexTwoCensus

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

/-- A row records the elements of a subgroup. From a listed row the checker
tests every possible index-two adjunction, represented by a left coset. -/
def valid (rows : Finset (Finset G)) : Prop :=
  {1} ∈ rows ∧
    ∀ N ∈ rows, ∀ g : G, g ∉ N → g*g ∈ N →
      (∀ n ∈ N, g*n*g⁻¹ ∈ N) →
      N ∪ N.image (fun n => g*n) ∈ rows

instance (rows : Finset (Finset G)) : Decidable (valid rows) := by
  unfold valid
  infer_instance

noncomputable def members (H : Subgroup G) : Finset G := by
  classical
  exact Finset.univ.filter (· ∈ H)

omit [DecidableEq G] in
@[simp] theorem mem_members {H : Subgroup G} {x : G} : x ∈ members H ↔ x ∈ H := by
  classical
  simp [members]

/-- Every subgroup of a finite binary group appears if the base and all
eligible index-two adjunctions have been checked. -/
theorem complete_of_local (hG : IsPGroup 2 G) (rows : Finset (Finset G))
    (base : {1} ∈ rows)
    (checked : ∀ N : Subgroup G, members N ∈ rows → ∀ g : G,
      g ∉ members N → g*g ∈ members N → (∀ n ∈ members N, g*n*g⁻¹ ∈ members N) →
      members N ∪ (members N).image (fun n => g*n) ∈ rows)
    (H : Subgroup G) : members H ∈ rows := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have all (n : ℕ) : ∀ H : Subgroup G, Nat.card H = n → members H ∈ rows := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hcard
      by_cases hb : H = ⊥
      · subst H
        have he : members (⊥ : Subgroup G) = {1} := by ext x; simp
        exact he ▸ base
      have hH := hG.to_subgroup H
      have : Group.IsNilpotent H := hH.isNilpotent
      have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hb
      obtain ⟨L,hcoat,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup H)).resolve_left bot_ne_top
      have hidx : L.index = 2 := hH.isCoatom_iff_index_eq_prime.1 hcoat
      have hnormal : L.Normal := L.normal_of_index_eq_two hidx
      obtain ⟨t,ht,hcoset⟩ := (L.index_eq_two_iff_exists_notMem_and').1 hidx
      let g : G := (t⁻¹ : H).val
      let N := L.map H.subtype
      have hm (x : H) : x.val ∈ N ↔ x ∈ L := by
        constructor
        · rintro ⟨y,hy,he⟩
          exact (Subtype.ext he : y = x) ▸ hy
        · intro hx
          exact ⟨x,hx,rfl⟩
      have hNcard : Nat.card N = Nat.card L :=
        (Nat.card_congr (L.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm
      have hlt : Nat.card N < n := by
        have hc := L.index_mul_card
        rw [hidx,hcard] at hc
        have hp : 0 < Nat.card L := Nat.card_pos
        omega
      have houtside : g ∉ members N := by
        intro hg
        apply ht
        simpa only [inv_inv] using L.inv_mem ((hm t⁻¹).mp (mem_members.mp hg))
      have hsquare : g*g ∈ members N := by
        have ht2 := (hcoset t).resolve_right ht
        exact mem_members.mpr ((hm (t⁻¹*t⁻¹)).mpr (by simpa only [mul_inv_rev] using L.inv_mem ht2))
      have hconj : ∀ x ∈ members N, g*x*g⁻¹ ∈ members N := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_members.mp hx
        exact mem_members.mpr ((hm (t⁻¹*y*(t⁻¹)⁻¹)).mpr (hnormal.conj_mem y hy t⁻¹))
      have hunion : members H = members N ∪ (members N).image (fun x => g*x) := by
        ext x
        simp only [mem_members,Finset.mem_union,Finset.mem_image]
        constructor
        · intro hx
          let y : H := ⟨x,hx⟩
          rcases hcoset y with hy | hy
          · refine Or.inr ⟨(t*y).val,(hm _).mpr hy,?_⟩
            change (t⁻¹*(t*y) : H).val = x
            simp [y]
          · exact Or.inl ((hm _).mpr hy)
        · rintro (hx | ⟨z,hz,rfl⟩)
          · exact Subgroup.map_subtype_le L hx
          · exact H.mul_mem (t⁻¹ : H).property (Subgroup.map_subtype_le L hz)
      rw [hunion]
      exact checked N (ih (Nat.card N) hlt N rfl) g houtside hsquare hconj
  exact all _ H rfl

theorem complete (hG : IsPGroup 2 G) (rows : Finset (Finset G)) (checked : valid rows)
    (H : Subgroup G) : members H ∈ rows :=
  complete_of_local hG rows checked.1 (fun N hN => checked.2 (members N) hN) H

omit [DecidableEq G] in
/-- Distinct evaluated words give a lower bound on the relative Frattini
denominator. Only membership of the letters in that denominator is needed. -/
theorem relIndex_le_of_distinct_words {k : ℕ} (D N : Subgroup G) (hDN : D ≤ N)
    (words : Fin k → List G) (hmem : ∀ i, ∀ g ∈ words i, g ∈ D)
    (hwords : Function.Injective (fun i => (words i).prod))
    (hsize : Nat.card N ≤ 8*k) : D.relIndex N ≤ 8 := by
  have hc : k ≤ Nat.card D := by
    let f (i : Fin k) : D := ⟨(words i).prod,D.list_prod_mem (hmem i)⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f
      (fun _ _ eq => hwords (congrArg Subtype.val eq))
  have hi := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN] at hi
  have hb : D.relIndex N * Nat.card D ≤ 8 * Nat.card D := by
    rw [hi]
    exact hsize.trans (Nat.mul_le_mul_left _ hc)
  exact Nat.le_of_mul_le_mul_right hb Nat.card_pos

/-- info: 'Erdos1162.IndexTwoCensus.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-- info: 'Erdos1162.IndexTwoCensus.relIndex_le_of_distinct_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relIndex_le_of_distinct_words

end Erdos1162.IndexTwoCensus
