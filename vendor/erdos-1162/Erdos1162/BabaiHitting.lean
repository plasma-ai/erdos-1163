module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card

/-!
# Separating tuples for colored rows and group order bounds

Let `X` be finite with `n = |X| > 1`, and suppose that for every `x ≠ y` in `X`, rows `x` and `y` of
a coloring on `X × X` differ in at least `d` columns. If `n ≤ d * r`, a union bound gives a
separating tuple of length `t = r * (2 * Nat.log 2 n + 2)`, so a finite group acting faithfully on
`X` and preserving the coloring has order at most `n^t` (`card_group_le_of_row_separation`). For
`n ≤ (4*d)^2`, `card_group_le_of_sqrt_row_separation` gives the exponent
`8*(Nat.sqrt (n-1)+1)*(Nat.log 2 n+1)`.
-/

@[expose] public section

/-!
# Separating colored rows

The tuple counting and order arguments follow Sections 5 through 7 of
Babai's *Primitive coherent configurations and the order of uniprimitive
permutation groups*.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162.BabaiHitting

/-- A logarithmic number of batches suffices for the hitting-set union bound. -/
theorem hitting_set_union_bound {n d r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hd : d ≤ n) (hcover : n ≤ d*r) :
    n^2 * (n-d)^(r*(2*Nat.log 2 n+2)) < n^(r*(2*Nat.log 2 n+2)) := by
  let a := n-d
  let k := 2*Nat.log 2 n+2
  change n^2 * a^(r*k) < n^(r*k)
  rw [pow_mul a,pow_mul n]
  have ha : a ≤ r*d := (Nat.sub_le _ _).trans (by rwa [Nat.mul_comm])
  have hgap : 2 * a^r ≤ n^r := by
    have hb := pow_add_mul_le_add_pow (a := a) (b := d) (Nat.zero_le _) (Nat.zero_le _) r
    rw [show a+d=n from Nat.sub_add_cancel hd] at hb
    have hprod : a^r ≤ r*a^(r-1)*d := by
      calc
        a^r = a^(r-1)*a := by rw [← pow_succ,show r-1+1=r by omega]
        _ ≤ a^(r-1)*(r*d) := Nat.mul_le_mul_left _ ha
        _ = _ := by ac_rfl
    calc
      2*a^r = a^r+a^r := two_mul _
      _ ≤ a^r+r*a^(r-1)*d := Nat.add_le_add_left hprod _
      _ ≤ n^r := hb
  have hn2 : n^2 < 2^k := by
    calc
      n^2 < (2^(Nat.log 2 n+1))^2 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) n) (by decide)
      _ = 2^k := by rw [← pow_mul]; congr 1; dsimp [k]; omega
  by_cases ha0 : a = 0
  · have hk : 0 < k := by dsimp [k]; omega
    simp [ha0,hr.ne',hk.ne',Nat.pow_pos hn]
  calc
    _ < 2^k * (a^r)^k :=
      (Nat.mul_lt_mul_right (Nat.pow_pos (Nat.pow_pos (Nat.pos_of_ne_zero ha0)))).2 hn2
    _ = (2*a^r)^k := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hgap _

/-- The union bound gives a tuple of labels that distinguishes every pair
of rows of the coloring. -/
theorem exists_row_separating_tuple {X C : Type*} [Finite X] (f : X → X → C) (d t : ℕ)
    (hsep : ∀ x y : X, x ≠ y → d ≤ Nat.card {z : X // f x z ≠ f y z})
    (hsmall : (Nat.card X)^2 * (Nat.card X-d)^t < (Nat.card X)^t) :
    ∃ a : Fin t → X, ∀ x y : X, x ≠ y → ∃ i, f x (a i) ≠ f y (a i) := by
  classical
  let P := {p : X × X // p.1 ≠ p.2}
  let A (p : P) := {z : X // f p.val.1 z = f p.val.2 z}
  let : Fintype P := Fintype.ofFinite _
  let (p : P) : Fintype (Fin t → A p) := Fintype.ofFinite _
  have hA (p : P) : Nat.card (A p) ≤ Nat.card X-d := by
    let T : Set X := {z | f p.val.1 z = f p.val.2 z}
    have h := Set.ncard_add_ncard_compl T
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at h
    change Nat.card (A p) + Nat.card {z : X // f p.val.1 z ≠ f p.val.2 z} =
      Nat.card X at h
    have hd := hsep p.val.1 p.val.2 p.property
    omega
  by_contra! h
  have hbad (a : Fin t → X) : ∃ p : P, ∀ i, f p.val.1 (a i) = f p.val.2 (a i) := by
    obtain ⟨x,y,hxy,he⟩ := h a
    exact ⟨⟨(x,y),hxy⟩,he⟩
  let e (a : Fin t → X) : Σ p : P, Fin t → A p :=
    ⟨(hbad a).choose,fun i => ⟨a i,(hbad a).choose_spec i⟩⟩
  let forget (a : Σ p : P, Fin t → A p) : Fin t → X := fun i => (a.2 i).val
  have he : Function.Injective e := fun _ _ h => congrArg forget h
  have hP : Nat.card P ≤ (Nat.card X)^2 := by
    rw [pow_two,← Nat.card_prod]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hc : Nat.card (Σ p : P, Fin t → A p) ≤ (Nat.card X)^2 * (Nat.card X-d)^t := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : P, (Nat.card X-d)^t := Finset.sum_le_sum (fun p _ => by
        rw [Nat.card_fun,Nat.card_fin]
        exact Nat.pow_le_pow_left (hA p) t)
      _ = Nat.card P * (Nat.card X-d)^t := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hP
  have ht := Nat.card_le_card_of_injective e he
  rw [Nat.card_fun,Nat.card_fin] at ht
  exact (not_le_of_gt hsmall) (ht.trans hc)

/-- A group preserving the coloring acts faithfully on the images of a row
separating tuple. -/
theorem card_group_le_of_row_separating_tuple {G X C : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (f : X → X → C) (t : ℕ)
    (hf : ∀ (g : G) (x y : X), f (g • x) (g • y) = f x y)
    (a : Fin t → X) (ha : ∀ x y : X, x ≠ y → ∃ i, f x (a i) ≠ f y (a i)) :
    Nat.card G ≤ (Nat.card X)^t := by
  let e (g : G) : Fin t → X := fun i => g • a i
  have he : Function.Injective e := by
    intro g h heg
    apply inv_injective
    apply eq_of_smul_eq_smul (α := X)
    intro x
    by_contra hx
    obtain ⟨i,hi⟩ := ha (g⁻¹ • x) (h⁻¹ • x) hx
    have hgi : g • a i = h • a i := congrFun heg i
    apply hi
    calc
      _ = f x (g • a i) := by simpa only [smul_inv_smul] using (hf g (g⁻¹ • x) (a i)).symm
      _ = f x (h • a i) := congrArg (f x) hgi
      _ = _ := by simpa only [smul_inv_smul] using hf h (h⁻¹ • x) (a i)
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective e he

/-- Dense row differences give an order estimate with logarithmically many
batches of labels. -/
theorem card_group_le_of_row_separation {G X C : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (f : X → X → C) (d r : ℕ)
    (hn : 1 < Nat.card X) (hr : 0 < r) (hcover : Nat.card X ≤ d*r)
    (hf : ∀ (g : G) (x y : X), f (g • x) (g • y) = f x y)
    (hsep : ∀ x y : X, x ≠ y → d ≤ Nat.card {z : X // f x z ≠ f y z}) :
    Nat.card G ≤ (Nat.card X)^(r*(2*Nat.log 2 (Nat.card X)+2)) := by
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hd := (hsep x y hxy).trans
    (Nat.card_le_card_of_injective (Subtype.val : {z : X // f x z ≠ f y z} → X)
      Subtype.val_injective)
  obtain ⟨a,ha⟩ := exists_row_separating_tuple f d _
    hsep (hitting_set_union_bound (Nat.zero_lt_one.trans hn) hr hd hcover)
  exact card_group_le_of_row_separating_tuple f _ hf a ha

/-- A square-root lower bound on row differences gives the
order estimate. For positive degree the square-root expression in the
exponent equals the ceiling of its square root. -/
theorem card_group_le_of_sqrt_row_separation {G X C : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (f : X → X → C) (d : ℕ)
    (hn : 1 < Nat.card X) (hcover : Nat.card X ≤ (4*d)^2)
    (hf : ∀ (g : G) (x y : X), f (g • x) (g • y) = f x y)
    (hsep : ∀ x y : X, x ≠ y → d ≤ Nat.card {z : X // f x z ≠ f y z}) :
    Nat.card G ≤ (Nat.card X)^(8*(Nat.sqrt (Nat.card X-1)+1)*(Nat.log 2 (Nat.card X)+1)) := by
  let s := Nat.sqrt (Nat.card X-1)+1
  have hs : Nat.card X ≤ s^2 := by
    have h := Nat.lt_succ_sqrt' (Nat.card X-1)
    change Nat.card X-1 < s^2 at h
    omega
  have hs' : s ≤ 4*d := by
    have h := Nat.sqrt_lt'.2 (show Nat.card X-1 < (4*d)^2 by omega)
    exact h
  have hr : 0 < 4*s := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have ht : Nat.card X ≤ d*(4*s) := calc
    _ ≤ s^2 := hs
    _ ≤ (4*d)*s := by rw [pow_two]; exact Nat.mul_le_mul_right _ hs'
    _ = _ := by ac_rfl
  have h := card_group_le_of_row_separation f d (4*s) hn hr ht hf hsep
  have he : (4*s)*(2*Nat.log 2 (Nat.card X)+2) = 8*s*(Nat.log 2 (Nat.card X)+1) := by
    calc
      _ = (4*s)*(2*(Nat.log 2 (Nat.card X)+1)) :=
        congrArg (fun k => (4*s)*k) (by omega)
      _ = (4*2)*s*(Nat.log 2 (Nat.card X)+1) := by ac_rfl
      _ = _ := rfl
  rwa [he] at h

end Erdos1162.BabaiHitting

/-- info: 'Erdos1162.BabaiHitting.card_group_le_of_sqrt_row_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BabaiHitting.card_group_le_of_sqrt_row_separation
