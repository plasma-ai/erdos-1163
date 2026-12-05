module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.BitVec
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# XOR directions of eight-point actions

For a group action on a nonempty set with labels satisfying `e(t • x) = c(t) ⊕ e(x)`, the actor
labels `c` add under composition (`xor_actor_mul`). A faithful action with injective `e` has
injective actor labels (`injective_xor_actor`). Given a bijective additive labelling of a group by
`BitVec 3`, every subgroup of order four supplies two independent directions that extend to a basis
by a third direction outside the subgroup (`exists_three_xor_directions`).
-/

public section

namespace Erdos1162

/-- The labels of an action by XOR add under composition. -/
theorem xor_actor_mul {K X : Type*} [Group K] [MulAction K X] [Nonempty X] {w : ℕ}
    {e : X → BitVec w} {c : K → BitVec w}
    (he : ∀ t x, e (t • x) = c t ^^^ e x) (t s : K) :
    c (t * s) = c t ^^^ c s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  apply (BitVec.xor_left_inj (e x)).mp
  rw [← he (t * s) x, mul_smul, he t, he s, BitVec.xor_assoc]

/-- In a faithful action with injective labels, distinct actors have distinct XOR words. -/
theorem injective_xor_actor {K X : Type*} [Group K] [MulAction K X] [FaithfulSMul K X] {w : ℕ}
    {e : X → BitVec w} {c : K → BitVec w}
    (hei : Function.Injective e) (he : ∀ t x, e (t • x) = c t ^^^ e x) :
    Function.Injective c := by
  intro t s h
  exact eq_of_smul_eq_smul fun x => hei (by rw [he t, he s, h])

/-- An eight-point XOR chart gives two independent directions in a subgroup
of order four and a third direction outside it. -/
theorem exists_three_xor_directions {K : Type*} [Group K] (P : Subgroup K)
    (hP : Nat.card P = 4) (c : K → BitVec 3)
    (hci : Function.Injective c) (hcs : Function.Surjective c)
    (hcmul : ∀ t s, c (t * s) = c t ^^^ c s) :
    ∃ t p q : K, t ∉ P ∧ p ∈ P ∧ q ∈ P ∧
      c t ≠ 0 ∧ c p ≠ 0 ∧ c q ≠ 0 ∧
      c t ≠ c p ∧ c t ≠ c q ∧ c p ≠ c q ∧ c t ^^^ c p ≠ c q := by
  classical
  let d : K ≃ Fin 8 := (Equiv.ofBijective c ⟨hci, hcs⟩).trans BitVec.equivFin.toEquiv
  let _ : Finite K := Finite.of_injective d d.injective
  have hK : Nat.card K = 8 := (Nat.card_congr d).trans (Nat.card_fin 8)
  obtain ⟨t, ht⟩ : ∃ t : K, t ∉ P := by
    by_contra! hall
    let f : K → P := fun u => ⟨u, hall u⟩
    have hle := Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)
    rw [hK, hP] at hle
    omega
  have hP₃ : 3 ≤ ENat.card P := by
    rw [ENat.card_eq_coe_natCard, hP]
    decide
  obtain ⟨p, hp, _⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) (1 : P)
  obtain ⟨q, hq, hqp⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) p
  have h1 : c 1 = 0 := by simpa only [one_mul, BitVec.xor_self, BitVec.ofNat_eq_ofNat] using hcmul 1 1
  have hzero {u : K} (hu : u ≠ 1) : c u ≠ 0 := fun h => hu (hci (h.trans h1.symm))
  refine ⟨t, p, q, ht, p.property, q.property, hzero ?_, hzero ?_, hzero ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => ht (h.symm ▸ P.one_mem)
  · exact fun h => hp (Subtype.ext h)
  · exact fun h => hq (Subtype.ext h)
  · exact fun h => ht (hci h ▸ p.property)
  · exact fun h => ht (hci h ▸ q.property)
  · exact fun h => hqp (Subtype.ext (hci h).symm)
  · intro h
    have he : t * (p : K) = q := hci ((hcmul t p).trans h)
    have hpq : t * (p : K) ∈ P := he.symm ▸ q.property
    exact ht (by simpa only [mul_inv_cancel_right] using P.mul_mem hpq (P.inv_mem p.property))

#print axioms xor_actor_mul
#print axioms injective_xor_actor
#print axioms exists_three_xor_directions

end Erdos1162
