module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-! Subgroups of a product of two groups of coprime orders.

Let `A` and `B` be groups whose orders are coprime (with `Nat.card`, so an infinite factor is
allowed only when the other factor is trivial). Every subgroup `L ≤ A × B` is the product of its
projections `π_A(L) × π_B(L)`. For finite factors, put `A₀ = {a | (a, 1) ∈ L}` and
`B₀ = {b | (1, b) ∈ L}`. The kernel of the projection of `L` to `A` is `1 × B₀`, so
`|L| = |π_A(L)| * |B₀|`, and likewise `|L| = |π_B(L)| * |A₀|`. Hence the indices
`[π_A(L) : A₀]` and `[π_B(L) : B₀]` agree; this common index divides both `|A|` and `|B|`, so it
is `1`.

Consequently, for finite `A` and `B` and a normal subgroup `L ⊴ A × B`, the normal generation
number of `L` is at most the larger of those of its projections: entrywise pairs of tuples that
normally generate the projections normally generate `L`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {A B : Type*} [Group A] [Group B]

/-- For finite factors of coprime orders, the projection of `L ≤ A × B` to `A` consists of first
entries of elements of `L` with second entry `1`. -/
private lemma map_fst_le_map_fst_inf_ker_snd [Finite A] [Finite B]
    (h : (Nat.card A).Coprime (Nat.card B)) (L : Subgroup (A × B)) :
    L.map (MonoidHom.fst A B) ≤ ((MonoidHom.snd A B).ker ⊓ L).map (MonoidHom.fst A B) := by
  set fA := MonoidHom.fst A B
  set fB := MonoidHom.snd A B
  -- The order of `L` is `|π_A(L)| * |L ∩ ker π_A|`, and also `|π_B(L)| * |L ∩ ker π_B|`.
  have hA : Nat.card (L.map fA) * Nat.card (fA.ker ⊓ L : Subgroup (A × B)) = Nat.card L := by
    rw [← relIndex_ker, relIndex_mul_card]
  have hB : Nat.card (L.map fB) * Nat.card (fB.ker ⊓ L : Subgroup (A × B)) = Nat.card L := by
    rw [← relIndex_ker, relIndex_mul_card]
  -- The two kernels meet trivially, so each projection is injective on the other kernel.
  have hker : fA.ker ⊓ fB.ker = ⊥ := eq_bot_iff.mpr fun x hx =>
    (mem_bot).mpr (Prod.ext (mem_inf.mp hx).1 (mem_inf.mp hx).2)
  have hA₀ : Nat.card ((fB.ker ⊓ L).map fA) = Nat.card (fB.ker ⊓ L : Subgroup (A × B)) := by
    rw [← relIndex_ker, ← relIndex_mul_card (H := fA.ker) (K := fB.ker ⊓ L), ← inf_assoc, hker,
      bot_inf_eq, card_bot, mul_one]
  have hB₀ : Nat.card ((fA.ker ⊓ L).map fB) = Nat.card (fA.ker ⊓ L : Subgroup (A × B)) := by
    rw [← relIndex_ker, ← relIndex_mul_card (H := fB.ker) (K := fA.ker ⊓ L), ← inf_assoc,
      inf_comm fB.ker, hker, bot_inf_eq, card_bot, mul_one]
  -- Write `|π_A(L)| = |A₀| * i` and `|π_B(L)| = |B₀| * j`.
  obtain ⟨i, hi⟩ : Nat.card (fB.ker ⊓ L : Subgroup (A × B)) ∣ Nat.card (L.map fA) :=
    hA₀ ▸ card_dvd_of_le (map_mono inf_le_right)
  obtain ⟨j, hj⟩ : Nat.card (fA.ker ⊓ L : Subgroup (A × B)) ∣ Nat.card (L.map fB) :=
    hB₀ ▸ card_dvd_of_le (map_mono inf_le_right)
  -- The indices `i` and `j` agree, and `i` divides `|A|` while `j` divides `|B|`.
  have hij : i = j := by
    have hpos : 0 < Nat.card (fA.ker ⊓ L : Subgroup (A × B)) *
        Nat.card (fB.ker ⊓ L : Subgroup (A × B)) := Nat.mul_pos Nat.card_pos Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hL := hA.trans hB.symm
    rw [hi, hj] at hL
    calc i * (Nat.card (fA.ker ⊓ L : Subgroup (A × B)) * Nat.card (fB.ker ⊓ L : Subgroup (A × B)))
        = Nat.card (fB.ker ⊓ L : Subgroup (A × B)) * i *
            Nat.card (fA.ker ⊓ L : Subgroup (A × B)) := by ring
      _ = Nat.card (fA.ker ⊓ L : Subgroup (A × B)) * j *
            Nat.card (fB.ker ⊓ L : Subgroup (A × B)) := hL
      _ = j * (Nat.card (fA.ker ⊓ L : Subgroup (A × B)) *
            Nat.card (fB.ker ⊓ L : Subgroup (A × B))) := by ring
  have hiA : i ∣ Nat.card A := (Dvd.intro_left _ hi.symm).trans (card_subgroup_dvd_card _)
  have hjB : j ∣ Nat.card B := (Dvd.intro_left _ hj.symm).trans (card_subgroup_dvd_card _)
  have hi₁ : i = 1 := Nat.eq_one_of_dvd_coprimes h hiA (hij ▸ hjB)
  refine (eq_of_le_of_card_ge (map_mono inf_le_right) ?_).ge
  rw [hA₀, hi, hi₁, mul_one]

/-- In a product of two groups of coprime orders, if `(a, b)` lies in a subgroup `L`, then so
does its left factor `(a, 1)` in `(a, b) = (a, 1) * (1, b)`. -/
theorem left_factor_mem_of_coprime (h : (Nat.card A).Coprime (Nat.card B)) {L : Subgroup (A × B)}
    {a : A} {b : B} (hab : (a, b) ∈ L) : (a, 1) ∈ L := by
  rcases Nat.eq_zero_or_pos (Nat.card A) with hA | hA
  · -- An infinite `A` forces `B` to be trivial.
    rw [hA, Nat.coprime_zero_left] at h
    have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp h).1
    rwa [Subsingleton.elim (1 : B) b]
  rcases Nat.eq_zero_or_pos (Nat.card B) with hB | hB
  · -- An infinite `B` forces `A` to be trivial.
    rw [hB, Nat.coprime_zero_right] at h
    have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp h).1
    rw [Subsingleton.elim a 1]
    exact L.one_mem
  have : Finite A := Nat.finite_of_card_ne_zero hA.ne'
  have : Finite B := Nat.finite_of_card_ne_zero hB.ne'
  obtain ⟨x, hx, hxa⟩ := map_fst_le_map_fst_inf_ker_snd h L ⟨(a, b), hab, rfl⟩
  have hx' : x = (a, 1) := Prod.ext hxa (mem_inf.mp hx).1
  exact hx' ▸ (mem_inf.mp hx).2

/-- In a product of two groups of coprime orders, if `(a, b)` lies in a subgroup `L`, then so
does its right factor `(1, b)` in `(a, b) = (a, 1) * (1, b)`. -/
theorem right_factor_mem_of_coprime (h : (Nat.card A).Coprime (Nat.card B))
    {L : Subgroup (A × B)} {a : A} {b : B} (hab : (a, b) ∈ L) : (1, b) ∈ L := by
  simpa using L.mul_mem (L.inv_mem (left_factor_mem_of_coprime h hab)) hab

/-- In a product of two groups of coprime orders, every subgroup is the product of its
projections to the two factors. -/
theorem prod_map_fst_map_snd_eq_of_coprime (h : (Nat.card A).Coprime (Nat.card B))
    (L : Subgroup (A × B)) :
    (L.map (MonoidHom.fst A B)).prod (L.map (MonoidHom.snd A B)) = L := by
  -- A product `H × K` lies below `L` exactly when the images of `H` and `K` under the two
  -- inclusions do, and `L` lies below the product of its projections.
  refine le_antisymm (prod_le_iff.mpr ⟨?_, ?_⟩) (le_prod_iff.mpr ⟨le_rfl, le_rfl⟩)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact left_factor_mem_of_coprime h hx
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact right_factor_mem_of_coprime h hx

/-- The projection to `A` of a normal subgroup of `A × B` is normal in `A`. -/
instance map_fst_normal (L : Subgroup (A × B)) [L.Normal] :
    (L.map (MonoidHom.fst A B)).Normal :=
  Normal.map inferInstance _ fun a => ⟨(a, 1), rfl⟩

/-- The projection to `B` of a normal subgroup of `A × B` is normal in `B`. -/
instance map_snd_normal (L : Subgroup (A × B)) [L.Normal] :
    (L.map (MonoidHom.snd A B)).Normal :=
  Normal.map inferInstance _ fun b => ⟨(1, b), rfl⟩

/-- For finite groups `A` and `B` of coprime orders and a normal subgroup `L` of `A × B`, the
normal generation number of `L` in `A × B` is at most the larger of the normal generation numbers
of its projections in `A` and in `B`. -/
theorem normalGenerationNumber_le_max_of_coprime [Finite A] [Finite B]
    (h : (Nat.card A).Coprime (Nat.card B)) (L : Subgroup (A × B)) [L.Normal] :
    normalGenerationNumber L ≤
      max (normalGenerationNumber (L.map (MonoidHom.fst A B)))
        (normalGenerationNumber (L.map (MonoidHom.snd A B))) := by
  -- Tuples of the common length normally generating the two projections.
  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le
    (N := L.map (MonoidHom.fst A B)) (le_max_left _ _)
  obtain ⟨g, hg⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le
    (N := L.map (MonoidHom.snd A B)) (le_max_right _ _)
  refine normalGenerationNumber_le (f := fun i => (f i, g i)) ?_
  -- The entrywise pairs lie in `L`.
  have hfg : ∀ i, (f i, g i) ∈ L := fun i =>
    (prod_map_fst_map_snd_eq_of_coprime h L).le
      (mem_prod.mpr ⟨hf.le (subset_normalClosure (Set.mem_range_self i)),
        hg.le (subset_normalClosure (Set.mem_range_self i))⟩)
  set M := normalClosure (Set.range fun i => (f i, g i))
  refine le_antisymm (normalClosure_le_normal (Set.range_subset_iff.mpr hfg)) ?_
  -- Both `L` and `M` are products of their projections, and those of `M` contain the tuples.
  refine (prod_map_fst_map_snd_eq_of_coprime h L).symm.trans_le
    ((prod_mono ?_ ?_).trans (prod_map_fst_map_snd_eq_of_coprime h M).le)
  · rw [← hf]
    exact normalClosure_le_normal (Set.range_subset_iff.mpr fun i =>
      ⟨(f i, g i), subset_normalClosure (Set.mem_range_self i), rfl⟩)
  · rw [← hg]
    exact normalClosure_le_normal (Set.range_subset_iff.mpr fun i =>
      ⟨(f i, g i), subset_normalClosure (Set.mem_range_self i), rfl⟩)

end Erdos1162
