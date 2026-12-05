module

public import Erdos1162.CenterlessSimpleProduct
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugation by a transitive centerless normal subgroup

Defines `IsCenterFree` and proves that isomorphic finite centerless groups have the same outer
automorphism order (`innerIndex_congr`). If a centerless normal subgroup `M` acts transitively in a
faithful action of a finite group `G` on a nonempty finite set `X`, then `|G/M|` divides
`c * |Out(M)|` for some `0 < c ≤ |X|` (`exists_quotient_order_dvd_mul_innerIndex`). For any `M ◁ G`
and `S ≤ G`, some divisor `r` of `|G/M|` satisfies `|S| = r * |S ∩ M|`
(`exists_order_factor_of_normal_intersection`).
-/

@[expose] public section

open MulAction

namespace Erdos1163

/-- Every element commuting with the whole group is the identity. -/
abbrev IsCenterFree (G : Type*) [Group G] : Prop :=
  ∀ a : G, (∀ b : G, a * b = b * a) → a = 1

/-- Conjugation by elements of a centerless group is faithful. -/
theorem card_innerAutomorphisms {G : Type*} [Group G] (hG : IsCenterFree G) :
    Nat.card (MulAut.conj : G →* MulAut G).range = Nat.card G := by
  let f : G →* MulAut G := MulAut.conj
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply bot_unique
    intro a ha
    apply Subgroup.mem_bot.mpr
    apply hG a
    intro b
    have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) b
    change a * b * a⁻¹ = b at h
    exact mul_inv_eq_iff_eq_mul.mp h
  exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

/-- Isomorphic finite centerless groups have the same outer automorphism order. -/
theorem innerIndex_congr {G H : Type*} [Group G] [Group H] [Finite G]
    (e : G ≃* H) (hG : IsCenterFree G) (hH : IsCenterFree H) :
    (MulAut.conj : G →* MulAut G).range.index = (MulAut.conj : H →* MulAut H).range.index := by
  have h₁ := (MulAut.conj : G →* MulAut G).range.index_mul_card
  have h₂ := (MulAut.conj : H →* MulAut H).range.index_mul_card
  rw [card_innerAutomorphisms hG] at h₁
  rw [card_innerAutomorphisms hH, ← Nat.card_congr e.toEquiv,
    ← Nat.card_congr (MulAut.congr e).toEquiv] at h₂
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h₁.trans h₂.symm)

private theorem conjNormal_ker_card_le {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (x : X) (M : Subgroup G) [M.Normal]
    [IsPretransitive M X] : Nat.card (MulAut.conjNormal (H := M)).ker ≤ Nat.card X := by
  let f := MulAut.conjNormal (H := M)
  have hcomm (a : f.ker) (m : M) : (a : G) * m = m * a := by
    have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp a.property) m
    have hv := congrArg Subtype.val h
    change ((f (a : G)) m : G) = (m : G) at hv
    rw [MulAut.conjNormal_apply] at hv
    exact mul_inv_eq_iff_eq_mul.mp hv
  apply Nat.card_le_card_of_injective (fun a : f.ker => (a : G) • x)
  intro a b hab
  change (a : G) • x = (b : G) • x at hab
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨m, rfl⟩ := exists_smul_eq M x y
  change (a : G) • ((m : G) • x) = (b : G) • ((m : G) • x)
  rw [← mul_smul, hcomm a m, ← mul_smul, hcomm b m, mul_smul, mul_smul, hab]

/-- If a centerless normal subgroup acts transitively, the quotient order
divides the outer automorphism group order times a positive integer at most
the degree. The integer is the order of the conjugation kernel. -/
theorem exists_quotient_order_dvd_mul_innerIndex {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (x : X) (M : Subgroup G) [M.Normal]
    [IsPretransitive M X] (hM : IsCenterFree M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ Nat.card X ∧
      Nat.card (G ⧸ M) ∣ c * (MulAut.conj : M →* MulAut M).range.index := by
  let f := MulAut.conjNormal (H := M)
  let I := (MulAut.conj : M →* MulAut M).range
  have hI : Nat.card I = Nat.card M := card_innerAutomorphisms hM
  have h := Nat.mul_dvd_mul_left (Nat.card f.ker) f.range.card_subgroup_dvd_card
  rw [Subgroup.card_ker_mul_card_range, ← I.index_mul_card, hI, ← mul_assoc,
    ← M.index_mul_card] at h
  exact ⟨Nat.card f.ker, Nat.card_pos, conjNormal_ker_card_le x M,
    Nat.dvd_of_mul_dvd_mul_right Nat.card_pos h⟩

/-- Restricting the quotient map to a subgroup splits its order into the
order of its intersection with the kernel and a divisor of the quotient order. -/
theorem exists_order_factor_of_normal_intersection {G : Type*} [Group G] [Finite G]
    (S M : Subgroup G) [M.Normal] :
    ∃ r : ℕ, r ∣ Nat.card (G ⧸ M) ∧ Nat.card S = r * Nat.card (S ⊓ M : Subgroup G) := by
  let f := (QuotientGroup.mk' M).comp S.subtype
  have hker : f.ker = (S ⊓ M).subgroupOf S := by
    ext a
    change (a.val : G ⧸ M) = 1 ↔ a.val ∈ S ∧ a.val ∈ M
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun ha => ⟨a.property, ha⟩, And.right⟩
  refine ⟨Nat.card f.range, f.range.card_subgroup_dvd_card, ?_⟩
  rw [mul_comm, ← Subgroup.card_ker_mul_card_range f, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : S ⊓ M ≤ S)).toEquiv]

end Erdos1163
