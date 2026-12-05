module

public import Mathlib.Data.Nat.Basic
public import Erdos1162.ElementaryKernelOrbitMaps
import Mathlib.Tactic.Ring

/-!
# Lift budget for elementary kernel layers

For fixed natural numbers `p,a,m` with `m > 0`, some `M > 0` gives
`p^(a s (t+r)+(b+1)t) ≤ 2^⌊s(s+b)/m⌋` whenever `M t ≤ s` and `M r ≤ s`
(`elementary_kernel_lift_budget`). For prime `p`, let `π : U → Q` be onto with elementary abelian
kernel of order at most `p^(a s)`, each invariant kernel subgroup cut out by conjugates of `t`
characters. Under `M t ≤ s` and `M rank(Q) ≤ s`, the orbit quotient map count for `J ≤ S_b`
increases from `Q` to `U` by at most the same factor `2^⌊s(s+b)/m⌋`.
-/

public section

set_option autoImplicit false

namespace Erdos1162

/-- If the number of kernel tests and the quotient rank are small fractions
of the block count, the elementary layer costs at most the prescribed
quadratic exponent. The cutoff is independent of the exterior degree. -/
theorem elementary_kernel_lift_budget (p a m : ℕ) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ (s b t r : ℕ),
      M*t ≤ s → M*r ≤ s →
      p^(a*s*(t+r)+(b+1)*t) ≤ 2^(s*(s+b)/m) := by
  let M := m*(p+1)*(2*a+1)
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hm (Nat.succ_pos _)) (Nat.succ_pos _)
  refine ⟨M,hM,?_⟩
  intro s b t r ht hr
  by_cases hzero : s = 0
  · subst s
    have ht' : t = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero ht)).resolve_left (ne_of_gt hM)
    have hr' : r = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hr)).resolve_left (ne_of_gt hM)
    simp [ht',hr']
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hzero
  let E := a*s*(t+r)+(b+1)*t
  have hk : M*(a*s*(t+r)) ≤ (2*a)*(s*(s+b)) := by
    calc
      _ = a*s*(M*t+M*r) := by ring
      _ ≤ a*s*(s+s) := Nat.mul_le_mul_left _ (Nat.add_le_add ht hr)
      _ = (2*a)*(s*s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have he : M*((b+1)*t) ≤ s*(s+b) := by
    calc
      _ = (b+1)*(M*t) := by ring
      _ ≤ (b+s)*s := Nat.mul_le_mul (Nat.add_le_add_left hs _) ht
      _ = _ := by ring
  have h := Nat.add_le_add hk he
  have h' : (2*a+1)*(m*((p+1)*E)) ≤ (2*a+1)*(s*(s+b)) := by
    calc
      _ = M*(a*s*(t+r)) + M*((b+1)*t) := by dsimp [M,E]; ring
      _ ≤ (2*a)*(s*(s+b)) + s*(s+b) := h
      _ = _ := by ring
  have hexp : (p+1)*E ≤ s*(s+b)/m :=
    (Nat.le_div_iff_mul_le hm).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_of_mul_le_mul_left h' (Nat.succ_pos _))
  calc
    _ ≤ (2^(p+1))^E := Nat.pow_le_pow_left
      (p.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _
    _ = 2^((p+1)*E) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- The lift count of an elementary compression kernel is uniform over all
exterior subgroups once the kernel tests and quotient generators fit the budget. -/
theorem elementary_kernel_orbit_map_budget (p a m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ {s b t : ℕ} {U Q V : Type}
      [Group U] [Finite U] [Group Q] [Finite Q] [AddCommGroup V]
      [Module (ZMod p) V] [Module.Finite (ZMod p) V]
      (π : U →* Q), Function.Surjective π → (π.ker ≃* Multiplicative V) →
      OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t →
      Nat.card π.ker ≤ p^(a*s) → M*t ≤ s → M*Group.rank Q ≤ s →
      ∀ J : Subgroup (Equiv.Perm (Fin b)),
        Nat.card (OrbitQuotientMap J U) ≤ 2^(s*(s+b)/m) * Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨M,hM,hbudget⟩ := elementary_kernel_lift_budget p a m hm
  refine ⟨M,hM,?_⟩
  intro s b t U Q V _ _ _ _ _ _ _ π hπ e hsep hcard ht hr J
  apply (elementary_kernel_quotient_maps_le p π hπ e hsep J).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (p^(a*s))^(t+Group.rank Q)*p^((b+1)*t) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)
    _ = p^(a*s*(t+Group.rank Q)+(b+1)*t) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := hbudget s b t (Group.rank Q) ht hr

end Erdos1162

/-- info: 'Erdos1162.elementary_kernel_lift_budget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_kernel_lift_budget

/-- info: 'Erdos1162.elementary_kernel_orbit_map_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_kernel_orbit_map_budget
