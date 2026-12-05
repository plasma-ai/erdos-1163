module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Group

/-!
# Oriented 3-cycles and star generators of alternating groups

Defines `threeCycle a b c = swap a b * swap b c` and gives its evaluation, inverse, rotations,
conjugates and support. Two 3-cycles whose supports meet in exactly two points multiply to a 3-cycle
when they traverse the common pair in opposite directions (`threeCycle_mul_inv`) and to two disjoint
swaps when they traverse it in the same direction (`threeCycle_mul`). The 3-cycles through a fixed
ordered pair of distinct points generate the alternating group
(`closure_threeCycle_star_eq_alternating`).
-/

@[expose] public section

namespace Erdos1163

open Equiv

variable {X : Type*} [DecidableEq X]

/-- The oriented cycle that sends `a` to `b`, `b` to `c`, and `c` to `a`
when the three points are distinct. -/
def threeCycle (a b c : X) : Perm X := swap a b * swap b c

theorem threeCycle_apply_first {a b c : X} (hab : a ≠ b) (hac : a ≠ c) :
    threeCycle a b c a = b := by
  simp [threeCycle, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac]

theorem threeCycle_apply_second {a b c : X} (hac : a ≠ c) (hbc : b ≠ c) :
    threeCycle a b c b = c := by
  simp [threeCycle, Perm.mul_apply, swap_apply_of_ne_of_ne hac.symm hbc.symm]

theorem threeCycle_apply_third (a b c : X) : threeCycle a b c c = a := by
  simp [threeCycle, Perm.mul_apply]

theorem threeCycle_apply_of_ne {a b c x : X} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    threeCycle a b c x = x := by
  simp [threeCycle, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb,
    swap_apply_of_ne_of_ne hb hc]

theorem threeCycle_inv (a b c : X) : (threeCycle a b c)⁻¹ = threeCycle c b a := by
  rw [threeCycle, mul_inv_rev, threeCycle]
  change swap b c * swap a b = swap c b * swap b a
  rw [swap_comm b c, swap_comm a b]

theorem threeCycle_rotate {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    threeCycle a b c = threeCycle b c a := by
  ext x
  by_cases ha : x = a
  · subst x
    rw [threeCycle_apply_first hab hac, threeCycle_apply_third]
  by_cases hb : x = b
  · subst x
    rw [threeCycle_apply_second hac hbc, threeCycle_apply_first hbc hab.symm]
  by_cases hc : x = c
  · subst x
    rw [threeCycle_apply_third, threeCycle_apply_second hab.symm hac.symm]
  rw [threeCycle_apply_of_ne ha hb hc, threeCycle_apply_of_ne hb hc ha]

/-- Relabeling an oriented 3-cycle relabels its three entries. -/
theorem threeCycle_conj (g : Perm X) (a b c : X) :
    g * threeCycle a b c * g⁻¹ = threeCycle (g a) (g b) (g c) := by
  have hswap (x y : X) : g * swap x y * g⁻¹ = swap (g x) (g y) := by
    exact symm_trans_swap_trans x y g
  simp only [threeCycle, ← hswap]
  group

section Finite

variable [Fintype X]

theorem threeCycle_support {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c).support = {a, b, c} := by
  exact Perm.support_swap_mul_swap (by simp [hab, hac, hbc])

theorem threeCycle_isThreeCycle {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c).IsThreeCycle := by
  rw [← card_support_eq_three_iff, threeCycle_support hab hac hbc]
  simp [hab, hac, hbc]

end Finite

/-- With a fixed pair, cycles of opposite orientations multiply to a 3-cycle. -/
theorem threeCycle_mul_inv {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    threeCycle a b c * (threeCycle a b d)⁻¹ = threeCycle a d c := by
  rw [threeCycle_inv]
  ext x
  simp only [Perm.mul_apply]
  by_cases ha : x = a
  · subst x
    rw [threeCycle_apply_third, threeCycle_apply_of_ne had.symm hbd.symm hcd.symm,
      threeCycle_apply_first had hac]
  by_cases hb : x = b
  · subst x
    rw [threeCycle_apply_second had.symm hab.symm, threeCycle_apply_first hab hac,
      threeCycle_apply_of_ne hab.symm hbd hbc]
  by_cases hc : x = c
  · subst x
    rw [threeCycle_apply_of_ne hcd hbc.symm hac.symm, threeCycle_apply_third, threeCycle_apply_third]
  by_cases hd : x = d
  · subst x
    rw [threeCycle_apply_first hbd.symm had.symm, threeCycle_apply_second hac hbc,
      threeCycle_apply_second hac hcd.symm]
  rw [threeCycle_apply_of_ne hd hb ha, threeCycle_apply_of_ne ha hb hc,
    threeCycle_apply_of_ne ha hd hc]

/-- With a fixed pair, cycles of the same orientation multiply to two disjoint swaps. -/
theorem threeCycle_mul {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    threeCycle a b c * threeCycle a b d = swap a c * swap b d := by
  ext x
  simp only [Perm.mul_apply]
  by_cases ha : x = a
  · subst x
    simp [threeCycle_apply_first hab had, threeCycle_apply_second hac hbc,
      swap_apply_of_ne_of_ne hab had]
  by_cases hb : x = b
  · subst x
    simp [threeCycle_apply_second had hbd, threeCycle_apply_of_ne had.symm hbd.symm hcd.symm,
      swap_apply_of_ne_of_ne had.symm hcd.symm]
  by_cases hc : x = c
  · subst x
    simp [threeCycle_apply_of_ne hac.symm hbc.symm hcd, threeCycle_apply_third,
      swap_apply_of_ne_of_ne hbc.symm hcd]
  by_cases hd : x = d
  · subst x
    simp [threeCycle_apply_third, threeCycle_apply_first hab hac,
      swap_apply_of_ne_of_ne hab.symm hbc]
  rw [threeCycle_apply_of_ne ha hb hd, threeCycle_apply_of_ne ha hb hc,
    swap_apply_of_ne_of_ne hb hd, swap_apply_of_ne_of_ne ha hc]

theorem threeCycle_mul_sq_eq_one {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (threeCycle a b c * threeCycle a b d) ^ 2 = 1 := by
  have h := Perm.disjoint_swap_swap (show [a, c, b, d].Nodup by
    simp [hab, hac, had, hbc.symm, hbd, hcd])
  rw [threeCycle_mul hab hac had hbc hbd hcd, h.commute.mul_pow]
  simp [pow_two]

private theorem threeCycle_mem_of_star {H : Subgroup (Perm X)} {a b : X}
    (hab : a ≠ b) (hstar : ∀ c, c ≠ a → c ≠ b → threeCycle a b c ∈ H)
    {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : threeCycle x y z ∈ H := by
  have hconj {g : Perm X} (hg : g ∈ H) {p q r : X} (h : threeCycle p q r ∈ H) :
      threeCycle (g p) (g q) (g r) ∈ H := by
    rw [← threeCycle_conj]
    exact H.mul_mem (H.mul_mem hg h) (H.inv_mem hg)
  have hfirst (p q : X) (hpa : p ≠ a) (hqa : q ≠ a) (hpq : p ≠ q) :
      threeCycle a p q ∈ H := by
    by_cases hp : p = b
    · subst p
      exact hstar q hqa hpq.symm
    by_cases hq : q = b
    · subst q
      rw [threeCycle_rotate hpa.symm hab hpq, ← threeCycle_inv]
      exact H.inv_mem (hstar p hpa hpq)
    have hm := hconj (H.inv_mem (hstar q hqa hq)) (hstar p hpa hp)
    rw [threeCycle_inv, threeCycle_apply_third, threeCycle_apply_second hqa hab.symm,
      threeCycle_apply_of_ne hpq hp hpa] at hm
    rwa [threeCycle_rotate hqa hpq.symm hpa.symm] at hm
  by_cases hxa : x = a
  · subst x
    exact hfirst y z hxy.symm hxz.symm hyz
  by_cases hya : y = a
  · subst y
    rw [threeCycle_rotate hxa hxz hyz]
    exact hfirst z x hyz.symm hxa hxz.symm
  by_cases hza : z = a
  · subst z
    rw [← threeCycle_rotate (Ne.symm hxa) (Ne.symm hya) hxy]
    exact hfirst x y hxa hya hxy
  have hbcase (p q : X) (hpa : p ≠ a) (hqa : q ≠ a) (hpb : p ≠ b) (hqb : q ≠ b)
      (hpq : p ≠ q) : threeCycle b p q ∈ H := by
    have hm := hconj (hstar p hpa hpb) (hstar q hqa hqb)
    rwa [threeCycle_apply_first hab hpa.symm, threeCycle_apply_second hpa.symm hpb.symm,
      threeCycle_apply_of_ne hqa hqb hpq.symm] at hm
  by_cases hxb : x = b
  · subst x
    exact hbcase y z hya hza hxy.symm hxz.symm hyz
  by_cases hyb : y = b
  · subst y
    rw [threeCycle_rotate hxy hxz hyz]
    exact hbcase z x hza hxa hyz.symm hxy hxz.symm
  by_cases hzb : z = b
  · subst z
    rw [← threeCycle_rotate hxz.symm hyz.symm hxy]
    exact hbcase x y hxa hya hxz hyz hxy
  have hm := hconj (H.inv_mem (hstar x hxa hxb)) (hfirst y z hya hza hyz)
  rwa [threeCycle_inv, threeCycle_apply_third, threeCycle_apply_of_ne hxy.symm hyb hya,
    threeCycle_apply_of_ne hxz.symm hzb hza] at hm

/-- The 3-cycles through a fixed ordered pair generate the alternating group. -/
theorem closure_threeCycle_star_eq_alternating [Fintype X] {a b : X} (hab : a ≠ b) :
    Subgroup.closure (Set.range fun c : {c : X // c ≠ a ∧ c ≠ b} => threeCycle a b c.val) =
      alternatingGroup X := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨⟨c, hca, hcb⟩, rfl⟩
    exact (threeCycle_isThreeCycle hab hca.symm hcb.symm).mem_alternatingGroup
  · rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro g hg
    have hg' : g.IsThreeCycle := hg
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hg'.card_support]; decide)
    have hn := (List.nodup_cons.mp (hg'.nodup_iff_mem_support.mpr hp)).1
    have hpq : p ≠ g p := fun h => hn (List.mem_cons.mpr (Or.inl h))
    have hpr : p ≠ g (g p) := fun h => hn (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h)))
    have hqr : g p ≠ g (g p) := fun h => hpq (g.injective h)
    rw [hg'.eq_swap_mul_swap_iff_mem_support.mpr hp]
    apply threeCycle_mem_of_star hab ?_ hpq hpr hqr
    intro c hca hcb
    exact Subgroup.subset_closure ⟨⟨c, hca, hcb⟩, rfl⟩

end Erdos1163
