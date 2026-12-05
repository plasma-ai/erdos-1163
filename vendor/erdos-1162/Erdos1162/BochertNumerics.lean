module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the Bochert inequality

For natural numbers `m` and `n` with `4 ≤ m`, `bochert_degree_le_ten_mul` derives `n ≤ 10m` from
`(m - 3)(n - m) ≤ 3(m - 1)^2`. `bochert_degree_le_ten_mul_of_coefficient` derives the same bound if
a natural number `a` satisfies `m ≤ 3(a + 1)` and `a(n - m) ≤ (m - 1)^2`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- An orbit of size at least four satisfying the Bochert inequality has
size at least one tenth of the full degree. -/
theorem bochert_degree_le_ten_mul {m n : ℕ} (hm : 4 ≤ m)
    (h : (m-3)*(n-m) ≤ 3*(m-1)^2) : n ≤ 10*m := by
  have hpoly : 3*(m-1)^2 ≤ (m-3)*(9*m) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 4+k-1=k+3 by omega,show 4+k-3=k+1 by omega]
    nlinarith [Nat.zero_le (k*k)]
  have hdiff : n-m ≤ 9*m := Nat.le_of_mul_le_mul_left (h.trans hpoly) (by omega)
  omega

/-- The coefficient from the separating-family construction implies the
same degree bound. -/
theorem bochert_degree_le_ten_mul_of_coefficient {a m n : ℕ} (hm : 4 ≤ m)
    (hma : m ≤ 3*(a+1)) (han : a*(n-m) ≤ (m-1)^2) : n ≤ 10*m := by
  have hcoeff : m-3 ≤ 3*a := by omega
  apply bochert_degree_le_ten_mul hm
  calc
    _ ≤ (3*a)*(n-m) := Nat.mul_le_mul_right _ hcoeff
    _ = 3*(a*(n-m)) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ han

end Erdos1162
