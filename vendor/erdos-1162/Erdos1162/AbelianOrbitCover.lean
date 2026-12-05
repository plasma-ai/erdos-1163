module

public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent
public import Erdos1162.TransitiveGeneration
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.SetLike.Fintype

/-!
# Orbit covers of permutation groups with regular orbit images

For `n > 0`, suppose `H ≤ S_n` has regular orbit images, as holds when `H` is abelian.
`exists_cover` places a 3-group `H` in a direct product of fibre groups of order `3^a` with
`a ≤ n/3`, and `exists_odd_cover` places an odd-order `H` in a product of odd order at most
`3^(⌊n/3⌋+1)`. If each member of a family lies in such a coded product with at most `B` subgroups,
`card_subgroups_of_cover` bounds the family size by `n^n (n!)^⌊log₂ n⌋ B`.
-/

@[expose] public section

namespace Erdos1162.AbelianOrbit

variable {n : ℕ}

/-- Fibers of a map that assigns one label to each orbit. -/
abbrev Fiber (f : Fin n → Fin n) (i : Fin n) := {x // f x = i}

/-- Combine independent permutations of the fibers into a permutation of the numbered points. -/
def combine (f : Fin n → Fin n) :
    (∀ i, Equiv.Perm (Fiber f i)) →* Equiv.Perm (Fin n) :=
  (Equiv.sigmaFiberEquiv f).permCongrHom.toMonoidHom.comp (Equiv.Perm.sigmaCongrRightHom _)

theorem combine_injective (f : Fin n → Fin n) : Function.Injective (combine f) :=
  (Equiv.sigmaFiberEquiv f).permCongrHom.injective.comp Equiv.Perm.sigmaCongrRightHom_injective

/-- A tuple of fiber permutations specifies one subgroup on each fiber. -/
abbrev Tuple (f : Fin n → Fin n) := Fin (Nat.log 2 n) → ∀ i, Equiv.Perm (Fiber f i)

abbrev component {f : Fin n → Fin n} (t : Tuple f) (i : Fin n) :=
  Subgroup.closure (Set.range (fun j => t j i))

abbrev Product {f : Fin n → Fin n} (t : Tuple f) := ∀ i, component t i

/-- Embed the product of the groups generated on the fibers in the symmetric group. -/
def realize {f : Fin n → Fin n} (t : Tuple f) : Product t →* Equiv.Perm (Fin n) :=
  (combine f).comp {
    toFun := fun g i => (g i).val
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

noncomputable def label (H : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) : Fin n :=
  (Quotient.mk (MulAction.orbitRel H (Fin n)) x).out

private theorem label_eq {H : Subgroup (Equiv.Perm (Fin n))} {x y : Fin n} :
    label H x = label H y ↔ ∃ h : H, h.val y = x := by
  change (Quotient.mk _ x).out = (Quotient.mk _ y).out ↔ _
  exact Quotient.out_inj.trans Quotient.eq

def restrict (H : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    H →* Equiv.Perm (Fiber (label H) i) where
  toFun h := h.val.subtypePerm (fun x => by
    have hh : label H (h.val x) = label H x := label_eq.mpr ⟨h, rfl⟩
    rw [hh])
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Two elements agreeing at a point agree on its orbit. This says that every
orbit image acts regularly and also applies to groups that are not abelian. -/
def RegularOrbitImages (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ (x : Fin n) (a b : H), a.val x = b.val x → ∀ g : H, a.val (g.val x) = b.val (g.val x)

theorem regularOrbitImages_of_commutative (H : Subgroup (Equiv.Perm (Fin n)))
    [IsMulCommutative H] : RegularOrbitImages H := by
  intro x a b h g
  have hc (k : H) : k.val (g.val x) = g.val (k.val x) := by
    change (k * g : H).val x = (g * k : H).val x
    rw [mul_comm' k g]
  exact (hc a).trans ((congrArg g.val h).trans (hc b).symm)

theorem card_range_le_fiber (H : Subgroup (Equiv.Perm (Fin n))) (hreg : RegularOrbitImages H)
    (i : Fin n) (x : Fiber (label H) i) :
    Nat.card (restrict H i).range ≤ Nat.card (Fiber (label H) i) := by
  let f (u : (restrict H i).range) := u.val x
  apply Nat.card_le_card_of_injective f
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  apply Subtype.ext
  apply Equiv.ext
  intro y
  apply Subtype.ext
  change a.val y = b.val y
  obtain ⟨g, hg⟩ := label_eq.mp (y.property.trans x.property.symm)
  have hx : a.val x = b.val x := congrArg Subtype.val h
  exact hg ▸ hreg x a b hx g

private theorem exists_tuple (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hreg : RegularOrbitImages H) : ∃ t : Tuple (label H),
      (∀ i, component t i = (restrict H i).range) ∧ H ≤ (realize t).range := by
  have hd (i : Fin n) : Group.rank (restrict H i).range ≤ Nat.log 2 n := by
    apply (rank_le_natLog_card _).trans (Nat.log_mono_right ?_)
    by_cases h : Nonempty (Fiber (label H) i)
    · exact (card_range_le_fiber H hreg i h.some).trans (by simpa only [Nat.card_fin] using
        (Finite.card_subtype_le (fun x => label H x = i)))
    · let := not_nonempty_iff.mp h
      exact (Nat.card_unique (α := (restrict H i).range)).le.trans hn
  choose t ht using fun i =>
    (exists_closure_range_eq_of_rank_le (H := (restrict H i).range) (hd i)).imp fun _ h => h.1
  let u : Tuple (label H) := fun j i => t i j
  have hu (i : Fin n) : component u i = (restrict H i).range := ht i
  refine ⟨u, hu, ?_⟩
  intro h hh
  let g : H := ⟨h, hh⟩
  let s : Product u := fun i => ⟨restrict H i g, by rw [hu]; exact ⟨g, rfl⟩⟩
  exact ⟨s, Equiv.ext fun _ => rfl⟩

theorem sum_fibers (f : Fin n → Fin n) : ∑ i, Nat.card (Fiber f i) = n := by
  exact Nat.card_sigma.symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv f)).trans (Nat.card_fin n))

private theorem three_mul_le_pow (a : ℕ) : 3 * a ≤ 3 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    cases a with
    | zero => decide
    | succ a =>
      rw [pow_succ (3 : ℕ) (a + 1)]
      omega

/-- Each 3-group with regular orbit images embeds in a product of order at most
`3^(n/3)`, specified by the orbit labels and logarithmically many permutations. -/
theorem exists_cover (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hreg : RegularOrbitImages H) (hp : IsPGroup 3 H) : ∃ (f : Fin n → Fin n) (t : Tuple f) (a : ℕ),
      a ≤ n / 3 ∧ Nat.card (Product t) = 3 ^ a ∧ H ≤ (realize t).range := by
  classical
  obtain ⟨u, hu, hH⟩ := exists_tuple hn H hreg
  have hpower (i : Fin n) : ∃ a, Nat.card (component u i) = 3 ^ a ∧
      3 * a ≤ Nat.card (Fiber (label H) i) := by
    rw [hu i]
    let r := restrict H i
    have hr := hp.of_surjective r.rangeRestrict r.rangeRestrict_surjective
    obtain ⟨a, ha⟩ := hr.exists_card_eq
    refine ⟨a, ha, ?_⟩
    by_cases h : Nonempty (Fiber (label H) i)
    · exact (three_mul_le_pow a).trans (ha ▸ card_range_le_fiber H hreg i h.some)
    · let := not_nonempty_iff.mp h
      have hc : Nat.card r.range = 1 := Nat.card_unique
      have hzero : a = 0 := by
        by_contra h
        have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a by omega)
        omega
      simp [hzero]
  choose a ha hb using hpower
  refine ⟨label H, u, ∑ i, a i, ?_, ?_, hH⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [← Finset.mul_sum, sum_fibers] at hs
    omega
  · rw [Nat.card_pi]
    simp only [ha, Finset.prod_pow_eq_pow_sum]

theorem cube_le_three_pow (m : ℕ) : m ^ 3 ≤ 3 ^ m := by
  by_cases hm : m < 3
  · interval_cases m <;> decide
  · replace hm : 3 ≤ m := by omega
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hh : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]
      exact hh.trans (by rw [pow_succ (3 : ℕ) m, Nat.mul_comm (3 ^ m)]; exact Nat.mul_le_mul_left _ ih)

/-- An odd-order group whose orbit images act regularly embeds into an odd-order
product of orbit groups with order at most `3^(n/3+1)`. -/
theorem exists_odd_cover (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hreg : RegularOrbitImages H) (hodd : Odd (Nat.card H)) :
    ∃ (f : Fin n → Fin n) (t : Tuple f), Odd (Nat.card (Product t)) ∧
      Nat.card (Product t) ≤ 3 ^ (n / 3 + 1) ∧ H ≤ (realize t).range := by
  classical
  obtain ⟨u, hu, hH⟩ := exists_tuple hn H hreg
  refine ⟨label H, u, ?_, ?_, hH⟩
  · rw [Nat.card_pi]
    exact Finset.prod_induction _ Odd (fun _ _ h₁ h₂ => h₁.mul h₂) odd_one fun i _ => by
      rw [hu]
      exact hodd.of_dvd_nat (Subgroup.card_range_dvd _)
  · have hb (i : Fin n) : Nat.card (component u i) ^ 3 ≤ 3 ^ Nat.card (Fiber (label H) i) := by
      rw [hu i]
      by_cases h : Nonempty (Fiber (label H) i)
      · exact (Nat.pow_le_pow_left (card_range_le_fiber H hreg i h.some) 3).trans (cube_le_three_pow _)
      · let := not_nonempty_iff.mp h
        rw [Nat.card_unique (α := (restrict H i).range), one_pow]
        exact Nat.pow_pos (by decide : 0 < 3)
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
    calc
      _ = ∏ i, (Nat.card (component u i)) ^ 3 := by rw [Nat.card_pi, Finset.prod_pow]
      _ ≤ ∏ i, 3 ^ Nat.card (Fiber (label H) i) := Finset.prod_le_prod' fun i _ => hb i
      _ = 3 ^ n := by rw [Finset.prod_pow_eq_pow_sum, sum_fibers]
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Count a family covered by products encoded by the orbit partition and tuples. -/
theorem card_subgroups_of_cover (P : Subgroup (Equiv.Perm (Fin n)) → Prop) (budget : ℕ)
    (hcover : ∀ H, P H → ∃ (f : Fin n → Fin n) (t : Tuple f),
      Nat.card (Subgroup (Product t)) ≤ budget ∧ H ≤ (realize t).range) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P H} ≤
      n^n * n.factorial ^ (Nat.log 2 n) * budget := by
  classical
  let Code := (f : Fin n → Fin n) × Tuple f
  let Good := {c : Code // Nat.card (Subgroup (Product c.2)) ≤ budget}
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // P H}
  have cover (x : A) : ∃ c : Good, x.val ≤ (realize c.val.2).range := by
    obtain ⟨f, t, hb, h⟩ := hcover x.val x.property
    exact ⟨⟨⟨f,t⟩, hb⟩, h⟩
  choose code hcode using cover
  let target (c : Good) := Subgroup (Product c.val.2)
  let encode (x : A) : (c : Good) × target c :=
    ⟨code x, x.val.comap (realize (code x).val.2)⟩
  let decode (y : (c : Good) × target c) := y.2.map (realize y.1.val.2)
  have hd (x : A) : decode (encode x) = x.val := Subgroup.map_comap_eq_self (hcode x)
  have hinj : Function.Injective encode := fun x y h =>
    Subtype.ext ((hd x).symm.trans ((congrArg decode h).trans (hd y)))
  have ht (f : Fin n → Fin n) : Nat.card (Tuple f) ≤ n.factorial ^ (Nat.log 2 n) := by
    rw [Nat.card_fun, Nat.card_fin]
    apply Nat.pow_le_pow_left
    simpa only [Nat.card_perm, Nat.card_fin] using
      Nat.card_le_card_of_injective (combine f) (combine_injective f)
  have hcodecard : Nat.card Good ≤ n^n * n.factorial ^ (Nat.log 2 n) := calc
    _ ≤ Nat.card Code := Finite.card_subtype_le _
    _ = ∑ f, Nat.card (Tuple f) := Nat.card_sigma
    _ ≤ ∑ _f : Fin n → Fin n, n.factorial ^ (Nat.log 2 n) := Finset.sum_le_sum fun f _ => ht f
    _ = _ := by simp
  calc
    _ ≤ Nat.card ((c : Good) × target c) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ c, Nat.card (target c) := Nat.card_sigma
    _ ≤ ∑ _c : Good, budget := Finset.sum_le_sum fun c _ => c.2
    _ = Nat.card Good * _ := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hcodecard

end Erdos1162.AbelianOrbit
