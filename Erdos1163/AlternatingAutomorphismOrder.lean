module

public import Erdos1163.AlternatingThreeCycleRecognition
import Erdos1163.AlternatingStarGenerators
import Erdos1163.ThreeCycleSupportFamily
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group

/-!
# Order of the automorphism group of alternating groups

For `n ≥ 7`, every automorphism of the alternating group on `Fin n` is conjugation by a permutation
of the points (`alternating_automorphism_conj_surjective`). The proof uses that automorphisms
preserve 3-cycles and that the images of the 3-cycles through a fixed ordered pair again share a
common pair. Hence some `C` gives `|Aut(A_n)| ≤ C |A_n|` for all `n ≥ 5`, with degrees five and six
covered by a fixed finite bound (`alternating_automorphism_order_bound`).
-/

public section

namespace Erdos1163

open Equiv

private theorem threeCycle_inv_flip {X : Type*} [DecidableEq X] {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c)⁻¹ = threeCycle b a c := by
  rw [threeCycle_inv, threeCycle_rotate hbc.symm hac.symm hab.symm]

private theorem cycle_or_inverse_of_support {X : Type*} [Fintype X] [DecidableEq X]
    {g : Perm X} (hg : g.IsThreeCycle) {a b c : X} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hs : g.support = {a, b, c}) :
    g = threeCycle a b c ∨ g = (threeCycle a b c)⁻¹ := by
  have ha : a ∈ g.support := by simp [hs]
  have hga : g a ∈ g.support := Perm.apply_mem_support.mpr ha
  have hgaa : g (g a) ∈ g.support := Perm.apply_mem_support.mpr hga
  have hd := hg.nodup_iff_mem_support.mpr ha
  have he := hg.eq_swap_mul_swap_iff_mem_support.mpr ha
  rw [hs] at hga hgaa
  simp only [Finset.mem_insert, Finset.mem_singleton] at hga hgaa
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  rcases hga with h | h | h
  · exact False.elim (hd.1.1 h.symm)
  · have hgb : g b = c := by rw [← h]; grind
    left
    simpa only [threeCycle, h, hgb] using he
  · have hgc : g c = b := by rw [← h]; grind
    right
    rw [threeCycle_inv, threeCycle_rotate hbc.symm hac.symm hab.symm,
      threeCycle_rotate hab.symm hbc hac]
    simpa only [threeCycle, h, hgc] using he

private theorem threeCycles_eq_or_inv_of_support_eq {X : Type*} [Fintype X] [DecidableEq X]
    {g h : Perm X} (hg : g.IsThreeCycle) (hh : h.IsThreeCycle) (hs : h.support = g.support) :
    h = g ∨ h = g⁻¹ := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by rw [hg.card_support]; decide)
  have hd := hg.nodup_iff_mem_support.mpr ha
  have he : g = threeCycle a (g a) (g (g a)) := hg.eq_swap_mul_swap_iff_mem_support.mpr ha
  have hs' := hs.trans (hg.support_eq_iff_mem_support.mpr ha)
  rw [he]
  apply cycle_or_inverse_of_support hh _ _ _ hs'
    <;> grind

private theorem exists_oriented_common_pair {X I : Type*} [Fintype X] [DecidableEq X] [Finite I]
    (g : I → Perm X) (hi : 5 ≤ Nat.card I) (hthree : ∀ i, (g i).IsThreeCycle)
    (hinj : Function.Injective (fun i => (g i).support))
    (hprod : ∀ ⦃i j⦄, i ≠ j → (g i * g j)^2 = 1) :
    ∃ a b : X, a ≠ b ∧ ∃ c : I → X, Function.Injective c ∧
      (∀ i, c i ≠ a ∧ c i ≠ b) ∧ ∀ i, g i = threeCycle a b (c i) := by
  classical
  have hcard (i : I) : (g i).support.card = 3 := (hthree i).card_support
  obtain ⟨T, hT, hsub⟩ := exists_common_pair_of_card_three (fun i => (g i).support) hi hcard hinj
    (fun _ _ hij => inter_support_card_ge_two_of_mul_sq_eq_one (hthree _) (hprod hij))
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  have rem (i : I) : ∃ z, z ≠ a ∧ z ≠ b ∧ (g i).support = {a, b, z} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show ((g i).support \ {a, b}).card = 1 by
      rw [Finset.card_sdiff_of_subset (hsub i), hcard, Finset.card_pair hab])
    have hzin : z ∈ (g i).support \ {a, b} := by rw [hz]; simp
    have hsubi := hsub i
    refine ⟨z, by grind, by grind, ?_⟩
    ext x
    constructor
    · intro hx
      by_cases hpair : x ∈ ({a, b} : Finset X)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair ⊢
        grind
      · have hxz := Finset.mem_sdiff.mpr ⟨hx, hpair⟩
        rw [hz, Finset.mem_singleton] at hxz
        simp [hxz]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hsubi (by simp)
      · exact hsubi (by simp)
      · exact (Finset.mem_sdiff.mp hzin).1
  choose c hca hcb hs using rem
  have hci : Function.Injective c := by
    intro i j hij
    apply hinj
    simp only [hs, hij]
  have ho (i : I) : g i = threeCycle a b (c i) ∨ g i = (threeCycle a b (c i))⁻¹ :=
    cycle_or_inverse_of_support (hthree i) hab (hca i).symm (hcb i).symm (hs i)
  by_cases hpos : ∀ i, g i = threeCycle a b (c i)
  · exact ⟨a, b, hab, c, hci, fun i => ⟨hca i, hcb i⟩, hpos⟩
  obtain ⟨j, hj⟩ := not_forall.mp hpos
  have hnegative (i : I) : g i = (threeCycle a b (c i))⁻¹ := by
    apply (ho i).resolve_left
    intro hip
    have hij : i ≠ j := fun he => hj (he ▸ hip)
    have hjn := (ho j).resolve_left hj
    have hp := hprod hij
    rw [hip, hjn, threeCycle_mul_inv hab (hca i).symm (hca j).symm
      (hcb i).symm (hcb j).symm (fun he => hij (hci he))] at hp
    have hdvd := orderOf_dvd_of_pow_eq_one hp
    rw [(threeCycle_isThreeCycle (hca j).symm (hca i).symm
      (fun he => hij (hci he.symm))).orderOf] at hdvd
    exact (by decide : ¬ (3 : ℕ) ∣ 2) hdvd
  refine ⟨b, a, hab.symm, c, hci, fun i => ⟨hcb i, hca i⟩, ?_⟩
  intro i
  rw [hnegative i, threeCycle_inv_flip hab (hca i).symm (hcb i).symm]

/-- Every automorphism in alternating degree at least seven is induced by
conjugation by a permutation of the points. -/
theorem alternating_automorphism_conj_surjective {n : ℕ} (hn : 7 ≤ n) :
    Function.Surjective (MulAut.conjNormal (H := alternatingGroup (Fin n))) := by
  classical
  let A := alternatingGroup (Fin n)
  intro f
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let I := {x : Fin n // x ≠ a ∧ x ≠ b}
  have hIcard : 5 ≤ Nat.card I := by
    have hdecomp := Fintype.card_subtype_compl (fun x : Fin n => x = a ∨ x = b)
    rw [Fintype.card_subtype_eq_or_eq_of_ne hab, Fintype.card_fin] at hdecomp
    have hI : Nat.card I = n - 2 := by
      rw [Nat.card_eq_fintype_card]
      simpa only [not_or, I] using hdecomp
    omega
  let t (i : I) : A :=
    ⟨threeCycle a b i.val, (threeCycle_isThreeCycle hab i.property.1.symm i.property.2.symm).mem_alternatingGroup⟩
  let g (i : I) : Perm (Fin n) := (f (t i)).val
  have hthree (i : I) : (g i).IsThreeCycle := alternating_automorphism_isThreeCycle hn f (t i)
    (threeCycle_isThreeCycle hab i.property.1.symm i.property.2.symm)
  have hlabel : Function.Injective (fun i : I => (t i).val.support) := by
    intro i j hij
    simp only [t, threeCycle_support hab i.property.1.symm i.property.2.symm,
      threeCycle_support hab j.property.1.symm j.property.2.symm] at hij
    have hx : i.val ∈ ({a, b, j.val} : Finset (Fin n)) := by rw [← hij]; simp
    apply Subtype.ext
    simpa only [Finset.mem_insert, Finset.mem_singleton, i.property.1, i.property.2,
      false_or] using hx
  have hginj : Function.Injective (fun i => (g i).support) := by
    intro i j hij
    rcases threeCycles_eq_or_inv_of_support_eq (hthree j) (hthree i) hij with he | he
    · have ht := f.injective (Subtype.ext he)
      exact hlabel (congrArg (fun x : A => x.val.support) ht)
    · have ht : t i = (t j)⁻¹ := f.injective
        (Subtype.ext (by simpa only [g, map_inv, Subgroup.coe_inv] using he))
      apply hlabel
      change (t i).val.support = (t j).val.support
      rw [ht, Subgroup.coe_inv, Perm.support_inv]
  have hprod ⦃i j : I⦄ (hij : i ≠ j) : (g i * g j)^2 = 1 := by
    have hij' : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have ht : (t i * t j)^2 = 1 := Subtype.ext
      (threeCycle_mul_sq_eq_one hab i.property.1.symm j.property.1.symm
        i.property.2.symm j.property.2.symm hij')
    change (A.subtype (f (t i)) * A.subtype (f (t j)))^2 = 1
    rw [← map_mul, ← map_pow, ← map_mul, ← map_pow, ht, map_one, map_one]
  obtain ⟨a', b', hab', c, hci, hc, hor⟩ :=
    exists_oriented_common_pair g hIcard hthree hginj hprod
  let p (x : Fin n) : Fin n :=
    if ha : x = a then a' else if hb : x = b then b' else c ⟨x, ha, hb⟩
  have hpa : p a = a' := by simp [p]
  have hpb : p b = b' := by simp [p, hab.symm]
  have hpc (i : I) : p i.val = c i := by simp [p, i.property.1, i.property.2]
  have split_point (x : Fin n) : x = a ∨ x = b ∨ ∃ i : I, i.val = x := by
    by_cases ha : x = a
    · exact Or.inl ha
    by_cases hb : x = b
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨⟨x, ha, hb⟩, rfl⟩)
  have hp : Function.Injective p := by
    intro x y hxy
    rcases split_point x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases split_point y with rfl | rfl | ⟨j, rfl⟩ <;>
      simp only [hpa, hpb, hpc, hab', hab'.symm, (hc _).1, (hc _).2,
        Ne.symm (hc _).1, Ne.symm (hc _).2] at hxy <;> try rfl
    exact congrArg Subtype.val (hci hxy)
  let σ : Perm (Fin n) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  have hgen : Subgroup.closure (Set.range t) = ⊤ := by
    apply Subgroup.map_injective A.subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, A.range_subtype, ← Set.range_comp]
    exact closure_threeCycle_star_eq_alternating hab
  refine ⟨σ, ?_⟩
  have hmaps : (MulAut.conjNormal (H := A) σ).toMonoidHom = f.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    apply Subtype.ext
    change ((MulAut.conjNormal (H := A) σ) (t i)).val = g i
    rw [MulAut.conjNormal_apply]
    change σ * threeCycle a b i.val * σ⁻¹ = g i
    rw [threeCycle_conj, hor i]
    change threeCycle (p a) (p b) (p i.val) = _
    rw [hpa, hpb, hpc]
  exact MulEquiv.ext fun x => DFunLike.congr_fun hmaps x

/-- A uniform bound on the order of the automorphism group relative to the
alternating group itself. Degrees five and six use a fixed finite bound. -/
theorem alternating_automorphism_order_bound :
    ∃ C : ℕ, ∀ n ≥ 5, Nat.card (MulAut (alternatingGroup (Fin n))) ≤
      C * Nat.card (alternatingGroup (Fin n)) := by
  refine ⟨(720 : ℕ).factorial, ?_⟩
  intro n hn
  let A := alternatingGroup (Fin n)
  by_cases hlarge : 7 ≤ n
  · have hcard := Nat.card_le_card_of_surjective _ (alternating_automorphism_conj_surjective hlarge)
    have hnon : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [← two_mul_nat_card_alternatingGroup] at hcard
    exact hcard.trans (Nat.mul_le_mul_right _ (Nat.factorial_le (by decide : 2 ≤ 720)))
  · have hsub : Nat.card A ≤ 720 := by
      have hcard := A.card_le_card_group
      rw [Nat.card_perm, Nat.card_fin] at hcard
      exact hcard.trans (Nat.factorial_le (show n ≤ 6 by omega))
    have hi : Function.Injective (fun f : MulAut A => f.toEquiv) := fun _ _ h =>
      MulEquiv.ext (Equiv.congr_fun h)
    have hcard := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_perm] at hcard
    exact hcard.trans ((Nat.factorial_le hsub).trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end Erdos1163
