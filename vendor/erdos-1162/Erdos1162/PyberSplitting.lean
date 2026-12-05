module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Splitting argument for doubly transitive groups

In a finite doubly transitive action on `X`, if every orbit of a subgroup `K` omits at least `|X|/r`
points for `r > 0`, then `card_good_translates` shows that at least `|G|/r` elements send any fixed
distinct pair into different `K`-orbits. In a faithful action, if the pointwise stabilizer of a
`k`-tuple has all orbits of size at most `|X|/2`, then `exists_base_of_halving_tuple` gives a base
of `2⌊log₂|X|⌋+2` translated tuples, and `card_group_le_of_halving_tuple` gives
`|G| ≤ |X|^(k(2⌊log₂|X|⌋+2))`.
-/

@[expose] public section

set_option autoImplicit false

open MulAction
open scoped BigOperators

namespace Erdos1162.PyberSplitting

variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

/-- Transport the fraction of ordered pairs separated by a subgroup to the
fraction of translates that separate any fixed ordered pair. -/
theorem card_good_translates (h₂ : IsMultiplyPretransitive G X 2) (K : Subgroup G) (r : ℕ)
    (hlarge : ∀ x : X, Nat.card X ≤ r*Nat.card {y : X // y ∉ orbit K x})
    {x y : X} (hxy : x ≠ y) :
    Nat.card G ≤ r*Nat.card {g : G // g • y ∉ orbit K (g • x)} := by
  classical
  let P := {p : X × X // p.1 ≠ p.2}
  let Good (p : P) := p.val.2 ∉ orbit K p.val.1
  let : Fintype X := Fintype.ofFinite X
  let : Fintype P := Fintype.ofFinite P
  let : Fintype {p : P // Good p} := Fintype.ofFinite _
  let e : {p : P // Good p} ≃ Σ u : X, {v : X // v ∉ orbit K u} :=
    ⟨fun p => ⟨p.val.val.1,p.val.val.2,p.property⟩,
      fun p => ⟨⟨(p.1,p.2.val),fun h => p.2.property (by
        have he : p.1 = p.2.val := h
        rw [← he]
        exact mem_orbit_self p.1)⟩,p.2.property⟩,
      by rintro ⟨⟨⟨u,v⟩,hne⟩,hv⟩; rfl,by rintro ⟨u,v,hv⟩; rfl⟩
  have hP : Nat.card P ≤ Nat.card X*Nat.card X := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hgood : Nat.card P ≤ r*Nat.card {p : P // Good p} := by
    rw [Nat.card_congr e,Nat.card_sigma,Finset.mul_sum]
    calc
      _ ≤ Nat.card X*Nat.card X := hP
      _ = ∑ _ : X, Nat.card X := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
      _ ≤ _ := Finset.sum_le_sum fun u _ => hlarge u
  let f (g : G) : P := ⟨g • (x,y),fun h => hxy ((MulAction.injective g) h)⟩
  let m := Nat.card {g : G // f g = f 1}
  have hf (p : P) : Nat.card {g : G // f g = p} = m := by
    obtain ⟨g,hu,hv⟩ := (is_two_pretransitive_iff.mp h₂) p.property (f 1).property
    have he : g • p.val = (f 1).val := Prod.ext hu hv
    apply Nat.card_congr ((Equiv.mulLeft g).subtypeEquiv ?_)
    intro a
    constructor
    · intro ha
      apply Subtype.ext
      change (g*a) • (x,y) = (f 1).val
      rw [mul_smul,← he]
      exact congrArg (g • ·) (congrArg Subtype.val ha)
    · intro ha
      apply Subtype.ext
      have hh := congrArg Subtype.val ha
      change (g*a) • (x,y) = (f 1).val at hh
      rw [mul_smul,← he] at hh
      exact MulAction.injective g hh
  have hG : Nat.card G = Nat.card P*m := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
    simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
  have hpre : Nat.card {g : G // Good (f g)} = Nat.card {p : P // Good p}*m := by
    let eGood := Equiv.sigmaSubtypeFiberEquivSubtype f (q := Good) (fun _ => Iff.rfl)
    rw [← Nat.card_congr eGood,Nat.card_sigma]
    simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
  change Nat.card G ≤ r*Nat.card {g : G // Good (f g)}
  rw [hG,hpre,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right m hgood

private theorem exists_testing_tuple {P A : Type*} [Finite P] [Finite A] [Nonempty A]
    (good : P → A → Prop) (s l : ℕ) (hs : 0 < s)
    (hP : Nat.card P < 2^l)
    (hgood : ∀ p, Nat.card A ≤ (s+1)*Nat.card {a : A // good p a}) :
    ∃ a : Fin (s*l) → A, ∀ p, ∃ i, good p (a i) := by
  classical
  let B (p : P) := {a : A // ¬good p a}
  let : Fintype P := Fintype.ofFinite P
  have hgap (p : P) : 2^l*(Nat.card (B p))^(s*l) ≤ (Nat.card A)^(s*l) := by
    let b := Nat.card (B p)
    let d := Nat.card {a : A // good p a}
    let T : Set A := {a | good p a}
    have he := Set.ncard_add_ncard_compl T
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at he
    have hd : b+d = Nat.card A := (Nat.add_comm b d).trans (show d+b = Nat.card A from he)
    have hh := hgood p
    change Nat.card A ≤ (s+1)*d at hh
    rw [Nat.add_mul,one_mul,← hd] at hh
    have hb : b ≤ s*d := Nat.le_of_add_le_add_right hh
    have hpow := pow_add_mul_le_add_pow (a := b) (b := d) (Nat.zero_le _) (Nat.zero_le _) s
    rw [hd] at hpow
    have hprod : b^s ≤ s*b^(s-1)*d := by
      calc
        b^s = b^(s-1)*b := by rw [← pow_succ,show s-1+1=s by omega]
        _ ≤ b^(s-1)*(s*d) := Nat.mul_le_mul_left _ hb
        _ = _ := by ac_rfl
    have hhalf : 2*b^s ≤ (Nat.card A)^s := by
      calc
        _ = b^s+b^s := two_mul _
        _ ≤ b^s+s*b^(s-1)*d := Nat.add_le_add_left hprod _
        _ ≤ _ := hpow
    change 2^l*b^(s*l) ≤ (Nat.card A)^(s*l)
    rw [pow_mul b,pow_mul (Nat.card A),← mul_pow]
    exact Nat.pow_le_pow_left hhalf _
  by_contra! h
  let code (a : Fin (s*l) → A) : Σ p : P, Fin (s*l) → B p :=
    ⟨(h a).choose,fun i => ⟨a i,(h a).choose_spec i⟩⟩
  let forget (a : Σ p : P, Fin (s*l) → B p) : Fin (s*l) → A := fun i => (a.2 i).val
  have hi : Function.Injective code := fun _ _ e => congrArg forget e
  have hc := Nat.card_le_card_of_injective code hi
  rw [Nat.card_fun,Nat.card_fin,Nat.card_sigma] at hc
  simp only [Nat.card_fun,Nat.card_fin] at hc
  have hp : 0 < (Nat.card A)^(s*l) := Nat.pow_pos Nat.card_pos
  apply (not_lt_of_ge (Nat.mul_le_mul_left (2^l) hc))
  calc
    _ = ∑ p : P, 2^l*(Nat.card (B p))^(s*l) := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : P, (Nat.card A)^(s*l) := Finset.sum_le_sum fun p _ => hgap p
    _ = Nat.card P*(Nat.card A)^(s*l) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
    _ < _ := (Nat.mul_lt_mul_right hp).mpr hP

/-- Taking logarithmically many batches of translates of a tuple yields a
base when the tuple stabilizer has uniformly large orbit complements. -/
theorem exists_base_of_large_orbit_complements [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) {I : Type*} (h : I → X) (r : ℕ)
    (hlarge : ∀ x : X,
      Nat.card X ≤ r*Nat.card {y : X // y ∉ orbit (fixingSubgroup G (Set.range h)) x}) :
    ∃ a : Fin (max 1 (r-1)*(2*Nat.log 2 (Nat.card X)+2)) → G,
      ∀ g : G, (∀ i j, g • (a i • h j) = a i • h j) → g = 1 := by
  let K := fixingSubgroup G (Set.range h)
  let P := {p : X × X // p.1 ≠ p.2}
  let good (p : P) (g : G) := g • p.val.2 ∉ orbit K (g • p.val.1)
  let s := max 1 (r-1)
  let l := 2*Nat.log 2 (Nat.card X)+2
  have hs : 0 < s := (show 0 < 1 by decide).trans_le (le_max_left _ _)
  have hr : r ≤ s+1 := by dsimp [s]; omega
  have hP : Nat.card P < 2^l := by
    have hc : Nat.card P ≤ (Nat.card X)^2 := by
      rw [pow_two,← Nat.card_prod]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    calc
      _ ≤ (Nat.card X)^2 := hc
      _ < (2^(Nat.log 2 (Nat.card X)+1))^2 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
      _ = 2^l := by rw [← pow_mul]; congr 1; dsimp [l]; omega
  obtain ⟨u,hu⟩ := exists_testing_tuple good s l hs hP (fun p =>
    (card_good_translates h₂ K r hlarge p.property).trans (Nat.mul_le_mul_right _ hr))
  refine ⟨fun i => (u i)⁻¹,fun g hg => ?_⟩
  apply eq_of_smul_eq_smul (α := X)
  intro x
  by_contra hx
  rw [one_smul] at hx
  let p : P := ⟨(x,g • x),Ne.symm hx⟩
  obtain ⟨i,hi⟩ := hu p
  have hK : u i*g*(u i)⁻¹ ∈ K := by
    apply (mem_fixingSubgroup_iff G).mpr
    rintro _ ⟨j,rfl⟩
    rw [mul_smul,mul_smul,hg i j,smul_inv_smul]
  apply hi
  refine mem_orbit_iff.mpr ⟨⟨u i*g*(u i)⁻¹,hK⟩,?_⟩
  change (u i*g*(u i)⁻¹) • (u i • x) = u i • (g • x)
  rw [mul_smul,inv_smul_smul,mul_smul]

omit [Finite G] in
/-- A tuple with trivial pointwise stabilizer bounds the group by the
number of possible images of that tuple. -/
theorem card_group_le_of_base {I : Type*} [Finite I] (a : I → X)
    (ha : ∀ g : G, (∀ i, g • a i = a i) → g = 1) :
    Nat.card G ≤ (Nat.card X)^(Nat.card I) := by
  let f (g : G) : I → X := fun i => g • a i
  have hf : Function.Injective f := by
    intro g u e
    have he (i : I) : g • a i = u • a i := congrFun e i
    have hfix : u⁻¹*g = 1 := ha _ (fun i => by rw [mul_smul,he i,inv_smul_smul])
    calc
      g = u*(u⁻¹*g) := by rw [mul_inv_cancel_left]
      _ = u := by rw [hfix,mul_one]
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective f hf

/-- If each orbit of the tuple stabilizer has size at most half of the
domain, logarithmically many translates of that tuple form a base. -/
theorem exists_base_of_halving_tuple [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) {I : Type*} (h : I → X)
    (hhalf : ∀ x : X, Nat.card (orbit (fixingSubgroup G (Set.range h)) x) ≤ Nat.card X/2) :
    ∃ a : Fin (2*Nat.log 2 (Nat.card X)+2) → G,
      ∀ g : G, (∀ i j, g • (a i • h j) = a i • h j) → g = 1 := by
  have hlarge (x : X) :
      Nat.card X ≤ 2*Nat.card {y : X // y ∉ orbit (fixingSubgroup G (Set.range h)) x} := by
    have he := Set.ncard_add_ncard_compl (orbit (fixingSubgroup G (Set.range h)) x)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at he
    have hx := hhalf x
    change Nat.card (orbit (fixingSubgroup G (Set.range h)) x) +
      Nat.card {y : X // y ∉ orbit (fixingSubgroup G (Set.range h)) x} = Nat.card X at he
    omega
  have he := exists_base_of_large_orbit_complements h₂ h 2 hlarge
  have hnum : max 1 (2-1 : ℕ) = 1 := rfl
  rw [hnum,one_mul] at he
  exact he

/-- Pyber's splitting argument gives a group order bound from a tuple
whose pointwise stabilizer has no orbit larger than half the domain. -/
theorem card_group_le_of_halving_tuple [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) {k : ℕ} (h : Fin k → X)
    (hhalf : ∀ x : X, Nat.card (orbit (fixingSubgroup G (Set.range h)) x) ≤ Nat.card X/2) :
    Nat.card G ≤ (Nat.card X)^(k*(2*Nat.log 2 (Nat.card X)+2)) := by
  obtain ⟨a,ha⟩ := exists_base_of_halving_tuple h₂ h hhalf
  let u (i : Fin (2*Nat.log 2 (Nat.card X)+2) × Fin k) := a i.1 • h i.2
  have hu (g : G) (hg : ∀ i, g • u i = u i) : g = 1 := ha g (fun i j => hg (i,j))
  simpa only [Nat.card_prod,Nat.card_fin,Nat.mul_comm] using card_group_le_of_base u hu

/-- The halving order bound for a finite set of fixed labels. -/
theorem card_group_le_of_halving_finset [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) (s : Finset X)
    (hhalf : ∀ x : X, 2*(orbit (fixingSubgroup G (s : Set X)) x).ncard ≤ Nat.card X) :
    Nat.card G ≤ (Nat.card X)^(s.card*(2*Nat.log 2 (Nat.card X)+2)) := by
  let h : ↥s → X := Subtype.val
  have hrange : Set.range h = (s : Set X) := Subtype.range_coe_subtype
  have hs (x : X) :
      Nat.card (orbit (fixingSubgroup G (Set.range h)) x) ≤ Nat.card X/2 := by
    rw [hrange,Nat.card_coe_set_eq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hhalf x)
  obtain ⟨a,ha⟩ := exists_base_of_halving_tuple h₂ h hs
  let u (i : Fin (2*Nat.log 2 (Nat.card X)+2) × ↥s) := a i.1 • h i.2
  have hu (g : G) (hg : ∀ i, g • u i = u i) : g = 1 := ha g (fun i j => hg (i,j))
  have hc : Nat.card ↥s = s.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [Nat.card_prod,Nat.card_fin,hc,Nat.mul_comm] using card_group_le_of_base u hu

end Erdos1162.PyberSplitting

/-- info: 'Erdos1162.PyberSplitting.card_group_le_of_halving_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.PyberSplitting.card_group_le_of_halving_tuple

/-- info: 'Erdos1162.PyberSplitting.card_group_le_of_halving_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.PyberSplitting.card_group_le_of_halving_finset
