module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SymmDiff

/-! Binary digit sets of the indices `0, …, 15`.

An index `a < 16` is `∑ j, a_j 2 ^ j` with binary digits `a_j`, for `j < 4`. It is
read both as the point `(a_0, a_1, a_2, a_3)` of `𝔽₂⁴` and as the squarefree
monomial in the variables `x_0, …, x_3` whose variables are the `j` with
`a_j = 1`. The digit set of `a` is that set of variables; it is a bijection from
the indices to the subsets of `Fin 4`, with inverse `T ↦ ∑ j ∈ T, 2 ^ j`. The
union of two indices, the erasure of a variable and the translate by a unit
vector are the bitwise operations on the integers, and act on digit sets as
union, erasure and symmetric difference. Indices are compared as integers; on
digit sets this is the colexicographic order. Every fact about all indices here
is settled by evaluation in the kernel. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

/-- The digit set `S(a)` of an index `a < 16`: the variables `j < 4` whose binary
digit in `a` is one. -/
def digitSet (a : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter fun j => a.val.testBit j.val

/-- A variable lies in the digit set of `a` iff the binary digit of `a` at it is one. -/
theorem mem_digitSet {a : Fin 16} {j : Fin 4} : j ∈ digitSet a ↔ a.val.testBit j.val = true := by
  simp [digitSet]

/-- The index whose digit set is `T`: the sum of `2 ^ j` over `j ∈ T`. -/
def ofDigitSet (T : Finset (Fin 4)) : Fin 16 :=
  ⟨∑ j ∈ T, 2 ^ j.val,
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset T.subset_univ) (by decide)⟩

/-- The index with digit set `T` is the integer `∑ j ∈ T, 2 ^ j`. -/
theorem val_ofDigitSet (T : Finset (Fin 4)) : (ofDigitSet T).val = ∑ j ∈ T, 2 ^ j.val :=
  rfl

/-- The index with the digit set of `a` is `a`. -/
@[simp]
theorem ofDigitSet_digitSet (a : Fin 16) : ofDigitSet (digitSet a) = a := by
  revert a
  decide +kernel

/-- The digit set of the index with digit set `T` is `T`. -/
@[simp]
theorem digitSet_ofDigitSet (T : Finset (Fin 4)) : digitSet (ofDigitSet T) = T := by
  revert T
  decide +kernel

/-- The digit set as a bijection from the indices to the subsets of `Fin 4`, with
inverse `T ↦ ∑ j ∈ T, 2 ^ j`. -/
def digitSetEquiv : Fin 16 ≃ Finset (Fin 4) where
  toFun := digitSet
  invFun := ofDigitSet
  left_inv := ofDigitSet_digitSet
  right_inv := digitSet_ofDigitSet

/-- The bijection `digitSetEquiv` is the digit set. -/
@[simp]
theorem coe_digitSetEquiv : ⇑digitSetEquiv = digitSet :=
  rfl

/-- The inverse of `digitSetEquiv` sends `T` to the index with digit set `T`. -/
@[simp]
theorem digitSetEquiv_symm_apply (T : Finset (Fin 4)) : digitSetEquiv.symm T = ofDigitSet T :=
  rfl

/-- The digit set is a bijection from the indices to the subsets of `Fin 4`. -/
theorem digitSet_bijective : Function.Bijective digitSet :=
  digitSetEquiv.bijective

/-- Distinct indices have distinct digit sets. -/
theorem digitSet_injective : Function.Injective digitSet :=
  digitSet_bijective.injective

/-- Two indices are equal iff their digit sets are. -/
@[simp]
theorem digitSet_inj {a b : Fin 16} : digitSet a = digitSet b ↔ a = b :=
  digitSet_injective.eq_iff

/-- An index is below `2 ^ r` iff its digit set lies in `{j | j < r}`. -/
theorem val_lt_two_pow_iff (a : Fin 16) (r : ℕ) :
    a.val < 2 ^ r ↔ ∀ j ∈ digitSet a, j.val < r := by
  rcases lt_or_ge r 4 with hr | hr
  · obtain ⟨r, rfl⟩ : ∃ r' : Fin 4, r'.val = r := ⟨⟨r, hr⟩, rfl⟩
    revert a r
    decide +kernel
  · refine ⟨fun _ j _ => lt_of_lt_of_le j.isLt hr, fun _ => ?_⟩
    calc a.val < 2 ^ 4 := a.isLt
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr

section Operations

/-- The union `a ∪ b` of two indices: the index whose digit set is `S(a) ∪ S(b)`,
the bitwise or of `a` and `b`. -/
def digitUnion (a b : Fin 16) : Fin 16 :=
  ⟨a.val ||| b.val, Nat.or_lt_two_pow (n := 4) a.isLt b.isLt⟩

/-- The index `a \ i`: the index whose digit set is `S(a)` without `i`, obtained by
clearing the binary digit of `a` at `i`. -/
def digitErase (a : Fin 16) (i : Fin 4) : Fin 16 :=
  ⟨a.val &&& (15 ^^^ 2 ^ i.val), lt_of_le_of_lt Nat.and_le_left a.isLt⟩

/-- The translate `a + e_i` of the point `a` by the `i`-th unit vector of `𝔽₂⁴`: the
index whose digit set is the symmetric difference of `S(a)` and `{i}`, obtained by
flipping the binary digit of `a` at `i`. -/
def translate (a : Fin 16) (i : Fin 4) : Fin 16 :=
  ⟨a.val ^^^ 2 ^ i.val,
    Nat.xor_lt_two_pow (n := 4) a.isLt (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

/-- The digit set of `a ∪ b` is `S(a) ∪ S(b)`. -/
@[simp]
theorem digitSet_digitUnion (a b : Fin 16) :
    digitSet (digitUnion a b) = digitSet a ∪ digitSet b := by
  revert a b
  decide +kernel

/-- The digit set of `a \ i` is `S(a)` without `i`. -/
@[simp]
theorem digitSet_digitErase (a : Fin 16) (i : Fin 4) :
    digitSet (digitErase a i) = (digitSet a).erase i := by
  revert a i
  decide +kernel

/-- The digit set of the translate `a + e_i` is the symmetric difference of `S(a)` and `{i}`. -/
@[simp]
theorem digitSet_translate (a : Fin 16) (i : Fin 4) :
    digitSet (translate a i) = symmDiff (digitSet a) {i} := by
  revert a i
  decide +kernel

/-- The union of indices is commutative. -/
theorem digitUnion_comm (a b : Fin 16) : digitUnion a b = digitUnion b a :=
  digitSet_injective (by rw [digitSet_digitUnion, digitSet_digitUnion, Finset.union_comm])

/-- The variable `i` does not lie in the digit set of `a \ i`. -/
theorem notMem_digitSet_digitErase (a : Fin 16) (i : Fin 4) : i ∉ digitSet (digitErase a i) := by
  rw [digitSet_digitErase]
  exact Finset.notMem_erase i _

/-- Erasing a variable outside the digit set leaves the index unchanged. -/
theorem digitErase_of_notMem {a : Fin 16} {i : Fin 4} (h : i ∉ digitSet a) :
    digitErase a i = a :=
  digitSet_injective (by rw [digitSet_digitErase, Finset.erase_eq_of_notMem h])

/-- As an integer, `a \ i = a - 2 ^ i` when `i ∈ S(a)`. -/
theorem val_digitErase {a : Fin 16} {i : Fin 4} (h : i ∈ digitSet a) :
    (digitErase a i).val = a.val - 2 ^ i.val := by
  revert h
  revert a i
  decide +kernel

/-- As an integer, `a + e_i` is `a - 2 ^ i` or `a + 2 ^ i` according as `i ∈ S(a)` or not. -/
theorem val_translate (a : Fin 16) (i : Fin 4) :
    (translate a i).val = if i ∈ digitSet a then a.val - 2 ^ i.val else a.val + 2 ^ i.val := by
  revert a i
  decide +kernel

/-- Translating twice by the same unit vector is the identity. -/
@[simp]
theorem translate_translate (a : Fin 16) (i : Fin 4) : translate (translate a i) i = a := by
  revert a i
  decide +kernel

/-- The translation `y ↦ y + e_i` is an involution. -/
theorem translate_involutive (i : Fin 4) : Function.Involutive fun a => translate a i :=
  fun a => translate_translate a i

/-- The translation `y ↦ y + e_i` is a permutation of the indices. -/
theorem translate_bijective (i : Fin 4) : Function.Bijective fun a => translate a i :=
  (translate_involutive i).bijective

/-- Translating `a \ i` by `e_i` gives back `a` when `i ∈ S(a)`. -/
theorem translate_digitErase {a : Fin 16} {i : Fin 4} (h : i ∈ digitSet a) :
    translate (digitErase a i) i = a := by
  revert h
  revert a i
  decide +kernel

/-- Erasing `i` from the translate `a + e_i` gives back `a` when `i ∉ S(a)`. -/
theorem digitErase_translate {a : Fin 16} {i : Fin 4} (h : i ∉ digitSet a) :
    digitErase (translate a i) i = a := by
  revert h
  revert a i
  decide +kernel

/-- The variable `i` lies in the digit set of `a + e_i` iff it does not lie in `S(a)`. -/
theorem mem_digitSet_translate {a : Fin 16} {i : Fin 4} :
    i ∈ digitSet (translate a i) ↔ i ∉ digitSet a := by
  rw [digitSet_translate, Finset.mem_symmDiff]
  simp

/-- Translating by `e_i` does not change the digits at variables other than `i`. -/
theorem mem_digitSet_translate_of_ne {a : Fin 16} {i j : Fin 4} (h : j ≠ i) :
    j ∈ digitSet (translate a i) ↔ j ∈ digitSet a := by
  rw [digitSet_translate, Finset.mem_symmDiff]
  simp [h]

end Operations

section Order

/-- On digit sets the order of indices is the colexicographic order. -/
theorem lt_iff_toColex_lt {a b : Fin 16} :
    a < b ↔ toColex (digitSet a) < toColex (digitSet b) := by
  revert a b
  decide +kernel

/-- An index whose digit set is strictly contained in that of `b` is below `b`. -/
theorem lt_of_digitSet_ssubset {a b : Fin 16} (h : digitSet a ⊂ digitSet b) : a < b := by
  revert h
  revert a b
  decide +kernel

/-- If `i` lies in both digit sets, then `a \ i < b \ i` iff `a < b`. -/
theorem digitErase_lt_digitErase_iff {a b : Fin 16} {i : Fin 4} (ha : i ∈ digitSet a)
    (hb : i ∈ digitSet b) : digitErase a i < digitErase b i ↔ a < b := by
  revert ha hb
  revert a b i
  decide +kernel

/-- As integers, `a ∪ b ≤ a + b`. -/
theorem val_digitUnion_le (a b : Fin 16) : (digitUnion a b).val ≤ a.val + b.val := by
  revert a b
  decide +kernel

/-- As integers, `a ∪ b = a + b` iff the digit sets of `a` and `b` are disjoint. -/
theorem val_digitUnion_eq_add_iff {a b : Fin 16} :
    (digitUnion a b).val = a.val + b.val ↔ Disjoint (digitSet a) (digitSet b) := by
  revert a b
  decide +kernel

/-- As integers, `a ∪ b = a + b` when the digit sets of `a` and `b` are disjoint. -/
theorem val_digitUnion_of_disjoint {a b : Fin 16} (h : Disjoint (digitSet a) (digitSet b)) :
    (digitUnion a b).val = a.val + b.val :=
  val_digitUnion_eq_add_iff.mpr h

/-- If `i ∈ S(a)`, `i ∉ S(c)` and `a \ i < c`, then `a < c + e_i`. -/
theorem lt_translate_of_digitErase_lt {a c : Fin 16} {i : Fin 4} (ha : i ∈ digitSet a)
    (hc : i ∉ digitSet c) (h : digitErase a i < c) : a < translate c i := by
  rw [← digitErase_lt_digitErase_iff ha (mem_digitSet_translate.mpr hc),
    digitErase_translate hc]
  exact h

end Order

end Erdos1162.AlgebraicNormalForm
