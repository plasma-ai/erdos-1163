module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-! The normal generation number of a subgroup.

The normal generation number of a subgroup `N` of a group `G` is the least length of a
tuple of elements of `G` whose normal closure in `G` is `N`, and `0` when there is no such
tuple. In a finite group every normal subgroup has such a tuple, and the minimum is also
attained by a finite set of elements of `N`. The number does not increase under surjective
homomorphisms, is preserved by isomorphisms, and is subadditive across the kernel and the
image of a surjective homomorphism. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {G Q : Type*} [Group G] [Group Q]

/-- The normal generation number of a subgroup `N` of `G`: the least length of a tuple of
elements of `G` whose normal closure in `G` is `N`, and `0` when there is no such tuple. -/
noncomputable def normalGenerationNumber (N : Subgroup G) : ℕ :=
  sInf {n | ∃ f : Fin n → G, normalClosure (Set.range f) = N}

/-- A tuple of length `n` whose entries have normal closure `N` bounds the normal generation
number of `N` by `n`. -/
theorem normalGenerationNumber_le {N : Subgroup G} {n : ℕ} {f : Fin n → G}
    (hf : normalClosure (Set.range f) = N) : normalGenerationNumber N ≤ n :=
  Nat.sInf_le ⟨f, hf⟩

/-- A finite set whose normal closure is `N` bounds the normal generation number of `N` by
its size. -/
theorem normalGenerationNumber_le_card {N : Subgroup G} {S : Finset G}
    (hS : normalClosure (S : Set G) = N) : normalGenerationNumber N ≤ S.card := by
  apply normalGenerationNumber_le (f := Subtype.val ∘ S.equivFin.symm)
  rw [S.equivFin.symm.surjective.range_comp, Subtype.range_val_subtype]
  exact hS

/-- The trivial subgroup has normal generation number `0`. -/
@[simp]
theorem normalGenerationNumber_bot : normalGenerationNumber (⊥ : Subgroup G) = 0 :=
  Nat.le_zero.mp (normalGenerationNumber_le (f := Fin.elim0) (by
    rw [Set.range_eq_empty, normalClosure_empty]))

/-- A finite normal subgroup is the normal closure of a tuple of its elements. -/
theorem exists_normalClosure_range_eq (N : Subgroup G) [N.Normal] [Finite N] :
    ∃ n, ∃ f : Fin n → G, normalClosure (Set.range f) = N := by
  refine ⟨Nat.card N, Subtype.val ∘ (Finite.equivFin N).symm, ?_⟩
  rw [(Finite.equivFin N).symm.surjective.range_comp, Subtype.range_val_subtype]
  exact normalClosure_eq_self N

/-- In a finite group, a normal subgroup is the normal closure of a tuple of every length at
least its normal generation number. -/
theorem exists_normalClosure_range_eq_of_normalGenerationNumber_le [Finite G]
    {N : Subgroup G} [N.Normal] {t : ℕ} (ht : normalGenerationNumber N ≤ t) :
    ∃ f : Fin t → G, normalClosure (Set.range f) = N := by
  obtain ⟨g, hg⟩ : ∃ g : Fin (normalGenerationNumber N) → G,
      normalClosure (Set.range g) = N :=
    Nat.sInf_mem (s := {n | ∃ f : Fin n → G, normalClosure (Set.range f) = N})
      (exists_normalClosure_range_eq N)
  -- Pad the shortest tuple with the identity.
  refine ⟨fun i => if h : (i : ℕ) < normalGenerationNumber N then g ⟨i, h⟩ else 1, ?_⟩
  apply le_antisymm
  · apply normalClosure_le_normal
    rw [Set.range_subset_iff]
    intro i
    split_ifs
    · exact hg.le (subset_normalClosure (Set.mem_range_self _))
    · exact one_mem N
  · refine hg.symm.trans_le (normalClosure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le ht⟩, dite_eq_left i.2⟩

/-- In a finite group, a normal subgroup has normal generation number at most `t` exactly
when it is the normal closure of a tuple of length `t`. -/
theorem normalGenerationNumber_le_iff [Finite G] {N : Subgroup G} [N.Normal] {t : ℕ} :
    normalGenerationNumber N ≤ t ↔ ∃ f : Fin t → G, normalClosure (Set.range f) = N :=
  ⟨exists_normalClosure_range_eq_of_normalGenerationNumber_le,
    fun ⟨_, hf⟩ => normalGenerationNumber_le hf⟩

/-- In a finite group, a normal subgroup is the normal closure of a set of its elements whose
size is its normal generation number. -/
theorem exists_finset_card_eq_normalGenerationNumber [Finite G] (N : Subgroup G) [N.Normal] :
    ∃ S : Finset G, (S : Set G) ⊆ N ∧ normalClosure (S : Set G) = N ∧
      S.card = normalGenerationNumber N := by
  classical
  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N) le_rfl
  have hS : normalClosure ((Finset.univ.image f : Finset G) : Set G) = N := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨Finset.univ.image f, fun _ hx => hS.le (subset_normalClosure hx), hS,
    le_antisymm ?_ (normalGenerationNumber_le_card hS)⟩
  exact Finset.card_image_le.trans (Finset.card_fin _).le

private lemma normalClosure_range_comp {n : ℕ} {π : G →* Q} (hπ : Function.Surjective π)
    (f : Fin n → G) :
    normalClosure (Set.range (π ∘ f)) = (normalClosure (Set.range f)).map π := by
  rw [Set.range_comp, Subgroup.map_normalClosure _ _ hπ]

/-- In a finite group, the image of a normal subgroup under a surjective homomorphism has
normal generation number at most that of the subgroup. -/
theorem normalGenerationNumber_map_le [Finite G] (π : G →* Q) (hπ : Function.Surjective π)
    (N : Subgroup G) [N.Normal] :
    normalGenerationNumber (N.map π) ≤ normalGenerationNumber N := by
  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N) le_rfl
  exact normalGenerationNumber_le (f := π ∘ f) (by rw [normalClosure_range_comp hπ, hf])

/-- An isomorphism preserves the normal generation number of every subgroup. -/
@[simp]
theorem normalGenerationNumber_map_equiv (e : G ≃* Q) (N : Subgroup G) :
    normalGenerationNumber (N.map (e : G →* Q)) = normalGenerationNumber N := by
  have he : Function.Surjective (e : G →* Q) := e.surjective
  unfold normalGenerationNumber
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm ∘ f, Subgroup.map_injective (f := (e : G →* Q)) e.injective ?_⟩
    have hef : (e : G →* Q) ∘ (e.symm ∘ f) = f := funext fun i => by simp
    rw [← normalClosure_range_comp he, hef, hf]
  · rintro ⟨f, hf⟩
    exact ⟨(e : G →* Q) ∘ f, by rw [normalClosure_range_comp he, hf]⟩

/-- In a finite group, the normal generation number of a normal subgroup `N` is at most the
normal generation number of `N ⊓ ker π` plus that of the image of `N` under a surjective
homomorphism `π`. -/
theorem normalGenerationNumber_le_inf_ker_add_map [Finite G] (π : G →* Q)
    (hπ : Function.Surjective π) (N : Subgroup G) [N.Normal] :
    normalGenerationNumber N ≤
      normalGenerationNumber (N ⊓ π.ker) + normalGenerationNumber (N.map π) := by
  have : Finite Q := Finite.of_surjective π hπ
  have : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  obtain ⟨a, ha⟩ :=
    exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N ⊓ π.ker) le_rfl
  obtain ⟨b, hb⟩ :=
    exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N.map π) le_rfl
  -- Lift the generators of the image to elements of `N`.
  choose c hcN hcb using fun i =>
    Subgroup.mem_map.mp (hb.le (subset_normalClosure (Set.mem_range_self (f := b) i)))
  have hac : Set.range a ⊆ Set.range (Fin.append a c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd _ i, Fin.append_left a c i⟩
  have hcc : Set.range c ⊆ Set.range (Fin.append a c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd _ i, Fin.append_right a c i⟩
  have hcN' : normalClosure (Set.range c) ≤ N := by
    apply normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact hcN i
  apply normalGenerationNumber_le (f := Fin.append a c)
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (Subgroup.mem_inf.mp (ha.le (subset_normalClosure (Set.mem_range_self j)))).1
    · rw [Fin.append_right]
      exact hcN j
  · intro x hx
    -- Match the image of `x` by an element `y` of the normal closure of the lifts.
    obtain ⟨y, hy, hyx⟩ : π x ∈ (normalClosure (Set.range c)).map π := by
      rw [← normalClosure_range_comp hπ, show π ∘ c = b from funext hcb, hb]
      exact Subgroup.mem_map_of_mem π hx
    have hk : y⁻¹ * x ∈ normalClosure (Set.range a) := by
      rw [ha]
      exact Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem (hcN' hy)) hx, by simp [hyx]⟩
    simpa using mul_mem (normalClosure_mono hcc hy) (normalClosure_mono hac hk)

/-- In a finite group, bounds `a` on the normal generation number of `N ⊓ ker π` and `b` on
that of the image of `N` under a surjective homomorphism `π` bound that of `N` by `a + b`. -/
theorem normalGenerationNumber_le_add_of_le [Finite G] (π : G →* Q)
    (hπ : Function.Surjective π) (N : Subgroup G) [N.Normal] {a b : ℕ}
    (ha : normalGenerationNumber (N ⊓ π.ker) ≤ a) (hb : normalGenerationNumber (N.map π) ≤ b) :
    normalGenerationNumber N ≤ a + b :=
  (normalGenerationNumber_le_inf_ker_add_map π hπ N).trans (Nat.add_le_add ha hb)

end Erdos1162
