module

public import Erdos1162.BinaryDegreeSixteenNormalFDispatch
public import Erdos1162.SmallDegreeTwoGroupNormalGeneration

/-!
# Center and abelianization of rank-five degree-16 actions

For a transitive 2-group `H ≤ S_16` of rank five, the abelianization has order `32` and each
nonabelian quotient by a normal subgroup inside `[H, H]` has center of order at most `16`
(`degreeSixteen_rank_five_abelianization_and_center`). In a faithful transitive action, evaluation
at a point is injective on the center (`faithful_transitive_center_eval_injective`), and the center
of `H` has order at most `8` (`degreeSixteen_rank_five_center_le_eight`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.BinaryNormalF

open Equiv MulAction

variable (H : Subgroup (Perm (Fin 16))) [IsPretransitive H (Fin 16)]

private theorem hasExcess_one_of_rank_five (hH : IsPGroup 2 H)
    (hrank : Group.rank H = 5) : HasExcess H 16 1 := by
  let : Group.IsNilpotent H := hH.isNilpotent
  have htop : normalGenerationNumber (⊤ : Subgroup H) = 5 := normalGenerationNumber_top_eq_rank.trans hrank
  refine ⟨⟨⊤,inferInstance,by rw [htop]; norm_num⟩,?_⟩
  intro M hM
  let : M.Normal := hM
  by_cases hproper : M = ⊤
  · rw [hproper,htop]
    norm_num
  have hle : normalGenerationNumber M ≤ 4 := by
    by_contra! hhi
    have hs := six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
      hH inferInstance (Nat.card_fin 16) M hproper hhi
    omega
  norm_num
  exact_mod_cast hle.trans (by decide : 4 ≤ 5)

/-- A rank-five binary action on sixteen points has abelianization order 32,
and each of its nonabelian quotients by a derived denominator has center order at most 16. -/
theorem degreeSixteen_rank_five_abelianization_and_center (hH : IsPGroup 2 H)
    (hrank : Group.rank H = 5) :
    Nat.card (Abelianization H) = 32 ∧ ∀ (J : Subgroup H) [J.Normal],
      J ≤ commutator H → (¬ ∀ x y : H ⧸ J, x*y=y*x) →
      Nat.card (Subgroup.center (H ⧸ J)) ≤ 16 := by
  have hexcess := hasExcess_one_of_rank_five H hH hrank
  have hOnly := (degreeSixteen_excess_one_rank_and_only_whole H hH hexcess).2
  have hexp := abelianization_sq_eq_one_of_excess_one hH hexcess hOnly
  have hA : Nat.card (Abelianization H) = 32 := by
    rw [card_abelianization_of_sq_eq_one hH hexp,hrank]
    decide
  refine ⟨hA,?_⟩
  intro J hJn hJ hnonab
  let : J.Normal := hJn
  let q := QuotientGroup.mk' J
  have hq := QuotientGroup.mk'_surjective J
  have hc := map_commutator_of_surjective hq
  let e : Abelianization (H ⧸ J) ≃* Abelianization H :=
    (QuotientGroup.quotientMulEquivOfEq hc.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient J (commutator H) hJ)
  have hExpQ (a : Abelianization (H ⧸ J)) : a^2 = 1 :=
    e.injective (by rw [map_pow,hexp,map_one])
  have heq := Nat.card_congr e.toEquiv
  rw [card_abelianization_of_sq_eq_one (hH.to_quotient J) hExpQ,
    card_abelianization_of_sq_eq_one hH hexp] at heq
  have hRankQ := (Nat.pow_right_injective (by decide : 1 < 2)) heq
  obtain ⟨V,_,_,_,_,hZ⟩ := normalFTarget_degree_sixteen H hH
    (fun x y => MulAction.exists_smul_eq H x y) 1 (Or.inl rfl) hexcess J hnonab (fun _ => hRankQ)
  have hLog : Real.logb 2 (Nat.card (Subgroup.centralizer (V : Set (H ⧸ J))) : ℝ) ≤ 4 := by
    simpa only [centralizerLog, Nat.cast_ofNat, show (16 : ℝ)/4 = 4 by norm_num] using hZ
  have hpos : (0 : ℝ) < Nat.card (Subgroup.centralizer (V : Set (H ⧸ J))) := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.centralizer (V : Set (H ⧸ J))))
  have hb := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp hLog
  norm_num at hb
  exact (Subgroup.card_le_of_le (Subgroup.center_le_centralizer _)).trans (by exact_mod_cast hb)

/-- Evaluation at one point determines a central element in a faithful transitive action. -/
theorem faithful_transitive_center_eval_injective {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] (x : X) :
    Function.Injective (fun z : Subgroup.center G => (z : G) • x) := by
  intro z w h
  change (z : G) • x = (w : G) • x at h
  let c : Subgroup.center G := w⁻¹ * z
  have hx : (c : G) • x = x := by
    change ((w : G)⁻¹ * (z : G)) • x = x
    rw [mul_smul,h,inv_smul_smul]
  have hone : (c : G) = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    rw [← mul_smul,← Subgroup.mem_center_iff.mp c.property g,mul_smul,hx,one_smul]
  exact Subtype.ext (inv_mul_eq_one.mp hone).symm

/-- The original center has order at most eight in a rank-five binary
transitive action on sixteen points. -/
theorem degreeSixteen_rank_five_center_le_eight (hH : IsPGroup 2 H)
    (hrank : Group.rank H = 5) : Nat.card (Subgroup.center H) ≤ 8 := by
  let ev (z : Subgroup.center H) := (z : H) • (0 : Fin 16)
  have hev : Function.Injective ev := faithful_transitive_center_eval_injective (0 : Fin 16)
  have hcard := Nat.card_le_card_of_injective ev hev
  rw [Nat.card_fin] at hcard
  have hne : Nat.card (Subgroup.center H) ≠ 16 := by
    intro he
    have hs := ((Nat.bijective_iff_injective_and_card ev).mpr
      ⟨hev,he.trans (Nat.card_fin 16).symm⟩).surjective
    have hi : Function.Injective (fun g : H => g • (0 : Fin 16)) := by
      intro g k h
      change g • (0 : Fin 16) = k • (0 : Fin 16) at h
      apply eq_of_smul_eq_smul (α := Fin 16)
      intro y
      obtain ⟨z,rfl⟩ := hs y
      change g • ((z : H) • (0 : Fin 16)) = k • ((z : H) • (0 : Fin 16))
      rw [← mul_smul,Subgroup.mem_center_iff.mp z.property g,mul_smul,h,
        ← mul_smul,← Subgroup.mem_center_iff.mp z.property k,mul_smul]
    have hH16 := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_fin] at hH16
    have hA := (degreeSixteen_rank_five_abelianization_and_center H hH hrank).1
    have hle := Nat.card_le_card_of_surjective (Abelianization.of : H →* Abelianization H)
      (QuotientGroup.mk'_surjective (commutator H))
    omega
  obtain ⟨k,hk⟩ := (hH.to_subgroup (Subgroup.center H)).exists_card_eq
  have hk4 : k < 4 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    have hl : 16 ≤ Nat.card (Subgroup.center H) := by simpa only [← hk] using h
    exact hne (le_antisymm hcard hl)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 3 by omega)

end Erdos1162.BinaryNormalF
