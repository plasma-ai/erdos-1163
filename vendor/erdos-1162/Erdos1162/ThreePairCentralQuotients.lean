module

public import Erdos1162.ThreePairEmbedding
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Normal quotients of a product with a group of order two

`central_binary_product_quotient_cases`: let `π : G → Q` be onto, with kernel contained in every
nontrivial normal subgroup of `G` and in `[G, ker π]`. Then every normal quotient of `G × C₂` is an
image of `Q × C₂`, or is isomorphic to `G` or to `G × C₂`.
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162

/-- An onto map with an absorbed kernel describes the three types of normal
quotients of a product with the binary cyclic group. -/
theorem central_binary_product_quotient_cases {G Q : Type} [Group G] [Group Q] [Finite G]
    (π : G →* Q) (hπ : Function.Surjective π)
    (hminimal : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup G), π.ker⁆)
    (N : Subgroup (G × Multiplicative (ZMod 2))) [N.Normal] :
    (∃ f : Q × Multiplicative (ZMod 2) →* ((G × Multiplicative (ZMod 2)) ⧸ N),
      Function.Surjective f) ∨
      Nonempty (((G × Multiplicative (ZMod 2)) ⧸ N) ≃* G) ∨
      Nonempty (((G × Multiplicative (ZMod 2)) ⧸ N) ≃* G × Multiplicative (ZMod 2)) := by
  classical
  let : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  let a := MonoidHom.fst G (Multiplicative (ZMod 2))
  let b := MonoidHom.snd G (Multiplicative (ZMod 2))
  let M := N.map a
  by_cases hM : M = ⊥
  · have hNC : N ≤ a.ker := by
      intro y hy
      have h : a y ∈ M := ⟨y,hy,rfl⟩
      rwa [hM,Subgroup.mem_bot] at h
    by_cases hN : N = ⊥
    · exact Or.inr (Or.inr ⟨(QuotientGroup.quotientMulEquivOfEq hN).trans
        QuotientGroup.quotientBot⟩)
    · let e : a.ker ≃ Multiplicative (ZMod 2) :=
        ⟨fun y => y.val.2,fun c => ⟨(1,c),rfl⟩,
          fun y => Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp y.property).symm rfl),
          fun _ => rfl⟩
      have hc : Nat.card a.ker = 2 := (Nat.card_congr e).trans
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))
      have he : N = a.ker := Subgroup.eq_of_le_of_card_ge hNC (by
        rw [hc]
        exact Nat.succ_le_of_lt (N.one_lt_card_iff_ne_bot.mpr hN))
      exact Or.inr (Or.inl ⟨(QuotientGroup.quotientMulEquivOfEq he).trans
        (QuotientGroup.quotientKerEquivOfSurjective a Prod.fst_surjective)⟩)
  · left
    let X := (MonoidHom.inl G (Multiplicative (ZMod 2))).range
    have hXM : X.map a = ⊤ := by
      apply top_unique
      intro g _
      exact ⟨(g,1),⟨g,rfl⟩,rfl⟩
    have hXZ : X ≤ b.ker := by
      rintro _ ⟨g,rfl⟩
      rfl
    have hMap : π.ker ≤ (⁅X,N⁆ : Subgroup (G × Multiplicative (ZMod 2))).map a := by
      rw [Subgroup.map_commutator,hXM]
      exact habsorb.trans (Subgroup.commutator_mono le_rfl
        (hminimal M (Subgroup.Normal.map inferInstance a Prod.fst_surjective) hM))
    have hRight : ⁅X,N⁆ ≤ b.ker :=
      (Subgroup.commutator_mono hXZ le_rfl).trans (Subgroup.commutator_le_left b.ker N)
    let p := π.prodMap (MonoidHom.id (Multiplicative (ZMod 2)))
    have hp : Function.Surjective p := Function.Surjective.prodMap hπ Function.surjective_id
    have hker : p.ker ≤ N := by
      intro y hy
      have hyG : y.1 ∈ π.ker := congrArg Prod.fst (MonoidHom.mem_ker.mp hy)
      have hyC : y.2 = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hy)
      obtain ⟨z,hz,he⟩ := hMap hyG
      have hzC : z.2 = 1 := hRight hz
      have hz' : z = y := Prod.ext he (hzC.trans hyC.symm)
      exact hz' ▸ Subgroup.commutator_le_right X N hz
    let q : ((G × Multiplicative (ZMod 2)) ⧸ p.ker) →* ((G × Multiplicative (ZMod 2)) ⧸ N) :=
      QuotientGroup.map p.ker N (MonoidHom.id _) hker
    have hq : Function.Surjective q :=
      QuotientGroup.map_surjective_of_surjective p.ker N (MonoidHom.id _)
        (QuotientGroup.mk'_surjective N) hker
    let e := QuotientGroup.quotientKerEquivOfSurjective p hp
    exact ⟨q.comp e.symm.toMonoidHom,hq.comp e.symm.surjective⟩

end Erdos1162
