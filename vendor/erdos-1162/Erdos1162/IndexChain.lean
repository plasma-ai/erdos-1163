module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Atoms

/-!
# Index-`p` chains of subgroups

An index-`p` step is a pair of subgroups `N ≤ M` with `N` normal in `M` and `[M : N] = p`. An
index-`p` chain of length `t` from `H` to `L` is a sequence of subgroups
`H = K 0 ≤ K 1 ≤ ⋯ ≤ K t = L` whose consecutive pairs are index-`p` steps. Only consecutive
normality is asked for: `H` need not be normal in `L`.

In a finite `p`-group a covering pair `H ⋖ K` is an index-`p` step, since `H` is a maximal subgroup
of the nilpotent group `K` (`IsPGroup.normal_subgroupOf_of_covBy`, `IsPGroup.relIndex_eq_of_covBy`).
Going down from `L` through covering steps gives an index-`p` chain from any subgroup `H ≤ L` to `L`
(`IsPGroup.exists_isIndexChain`). Relative indices multiply along a chain, so every index-`p` chain
from `H` to `L` has length `t` with `[L : H] = p ^ t` (`IsIndexChain.relIndex_eq_pow_length`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {G : Type*} [Group G] {p : ℕ}

/-- `N ≤ M` is an index-`p` step: `N` is a normal subgroup of `M` of relative index `p`. -/
structure IsIndexStep (p : ℕ) (N M : Subgroup G) : Prop where
  /-- The lower subgroup lies in the upper one. -/
  le : N ≤ M
  /-- The lower subgroup is normal in the upper one. -/
  normal : (N.subgroupOf M).Normal
  /-- The lower subgroup has relative index `p` in the upper one. -/
  relIndex_eq : N.relIndex M = p

/-- `K` is an index-`p` chain of length `t` from `H` to `L`: subgroups
`H = K 0 ≤ K 1 ≤ ⋯ ≤ K t = L` such that each `K (i - 1)` is a normal subgroup of `K i` of relative
index `p`. -/
structure IsIndexChain (p : ℕ) (H L : Subgroup G) {t : ℕ} (K : Fin (t + 1) → Subgroup G) :
    Prop where
  /-- The chain starts at `H`. -/
  apply_zero : K 0 = H
  /-- The chain ends at `L`. -/
  apply_last : K (Fin.last t) = L
  /-- Each pair `K (i - 1) ≤ K i` of consecutive subgroups is an index-`p` step. -/
  isIndexStep : ∀ i : Fin t, IsIndexStep p (K i.castSucc) (K i.succ)

namespace IsIndexChain

variable {H L M : Subgroup G} {t : ℕ}

/-- The subgroups of an index-`p` chain increase. -/
theorem monotone {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) : Monotone K :=
  Fin.monotone_iff_le_succ.mpr fun i => (hK.isIndexStep i).le

/-- Every subgroup of an index-`p` chain from `H` contains `H`. -/
theorem le_apply {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) (i : Fin (t + 1)) :
    H ≤ K i :=
  hK.apply_zero ▸ hK.monotone (Fin.zero_le i)

/-- Every subgroup of an index-`p` chain to `L` lies in `L`. -/
theorem apply_le {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) (i : Fin (t + 1)) :
    K i ≤ L :=
  hK.apply_last ▸ hK.monotone (Fin.le_last i)

/-- The two ends of an index-`p` chain from `H` to `L` satisfy `H ≤ L`. -/
theorem le {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) : H ≤ L :=
  hK.le_apply (Fin.last t) |>.trans_eq hK.apply_last

/-- Dropping the top subgroup of an index-`p` chain of length `t + 1` from `H` to `L` leaves an
index-`p` chain of length `t` from `H` to the subgroup below `L`. -/
theorem init {K : Fin (t + 2) → Subgroup G} (hK : IsIndexChain p H L K) :
    IsIndexChain p H (K (Fin.last t).castSucc) (Fin.init K) where
  apply_zero := hK.apply_zero
  apply_last := rfl
  isIndexStep i := by
    simpa only [Fin.init, Fin.succ_castSucc] using hK.isIndexStep i.castSucc

/-- The top pair of an index-`p` chain of length `t + 1` to `L` is an index-`p` step below `L`. -/
theorem isIndexStep_last {K : Fin (t + 2) → Subgroup G} (hK : IsIndexChain p H L K) :
    IsIndexStep p (K (Fin.last t).castSucc) L := by
  simpa only [Fin.succ_last, hK.apply_last] using hK.isIndexStep (Fin.last t)

/-- Adding an index-`p` step `M ≤ L` on top of an index-`p` chain from `H` to `M` gives an
index-`p` chain from `H` to `L`. -/
theorem snoc {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H M K) (hML : IsIndexStep p M L) :
    IsIndexChain p H L (Fin.snoc (α := fun _ => Subgroup G) K L) where
  apply_zero := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact hK.apply_zero
  apply_last := Fin.snoc_last _ _
  isIndexStep i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hK.apply_last]
      exact hML
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hK.isIndexStep i

/-- **Length of an index-`p` chain.** Relative indices multiply along an index-`p` chain, so a chain
of length `t` from `H` to `L` has `[L : H] = p ^ t`. -/
theorem relIndex_eq_pow_length {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) :
    H.relIndex L = p ^ t := by
  induction t generalizing L with
  | zero =>
    have hHL : H = L := hK.apply_zero.symm.trans hK.apply_last
    rw [hHL, Subgroup.relIndex_self, pow_zero]
  | succ t ih =>
    rw [← Subgroup.relIndex_mul_relIndex H _ L (hK.init.le) hK.isIndexStep_last.le,
      ih hK.init, hK.isIndexStep_last.relIndex_eq, pow_succ]

/-- For `p ≥ 2` the length of an index-`p` chain from `H` to `L` is determined by the relative
index: if `[L : H] = p ^ s`, the chain has length `s`. -/
theorem length_eq {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) (hp : 2 ≤ p)
    {s : ℕ} (hs : H.relIndex L = p ^ s) : t = s :=
  Nat.pow_right_injective hp (hK.relIndex_eq_pow_length.symm.trans hs)

end IsIndexChain

namespace IsPGroup

variable [Fact p.Prime] [Finite G] {H K L : Subgroup G}

/-- **Covering steps in a `p`-group.** A covering pair `H ⋖ K` in a finite `p`-group is an
index-`p` step: `H` is a maximal subgroup of `K`, so it is normal in the nilpotent group `K` and has
index `p` in it. -/
theorem isIndexStep_of_covBy (hG : IsPGroup p G) (h : H ⋖ K) : IsIndexStep p H K := by
  -- `H` is a maximal subgroup of `K`.
  have hmax : IsCoatom (H.subgroupOf K) := by
    refine ⟨fun htop => h.lt.not_ge (Subgroup.subgroupOf_eq_top.mp htop), fun M hM => ?_⟩
    -- The image of `M` in `G` lies strictly between `H` and `K`, unless it is `K`.
    have hle : M.map K.subtype ≤ K := Subgroup.map_subtype_le M
    have hHM : H < M.map K.subtype := by
      obtain ⟨z, hzM, hzH⟩ := IsConcreteLE.exists_of_lt hM
      refine lt_of_le_of_ne (fun y hy => ⟨⟨y, h.le hy⟩, hM.le ?_, rfl⟩) fun hHM => ?_
      · exact Subgroup.mem_subgroupOf.mpr hy
      · exact hzH (Subgroup.mem_subgroupOf.mpr (hHM ▸ ⟨z, hzM, rfl⟩))
    have hMK : M.map K.subtype = K := by
      by_contra hne
      exact h.2 hHM (lt_of_le_of_ne hle hne)
    refine eq_top_iff.mpr fun z _ => ?_
    have hz : (z : G) ∈ M.map K.subtype := by
      rw [hMK]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    rwa [show w = z from Subtype.ext hwz] at hw
  have := (hG.to_subgroup K).isNilpotent
  exact ⟨h.le,
    Subgroup.NormalizerCondition.normal_of_coatom _ Group.normalizerCondition_of_isNilpotent hmax,
    (hG.to_subgroup K).isCoatom_iff_index_eq_prime.mp hmax⟩

/-- **Covering steps in a `p`-group are normal.** If `H ⋖ K` in a finite `p`-group, then `H` is a
normal subgroup of `K`: it is a maximal subgroup of the nilpotent group `K`. -/
theorem normal_subgroupOf_of_covBy (hG : IsPGroup p G) (h : H ⋖ K) : (H.subgroupOf K).Normal :=
  (isIndexStep_of_covBy hG h).normal

/-- **Covering steps in a `p`-group have index `p`.** If `H ⋖ K` in a finite `p`-group, then
`[K : H] = p`: a maximal subgroup of a nilpotent `p`-group has index `p`. -/
theorem relIndex_eq_of_covBy (hG : IsPGroup p G) (h : H ⋖ K) : H.relIndex K = p :=
  (isIndexStep_of_covBy hG h).relIndex_eq

/-- **Index-`p` chains exist.** In a finite `p`-group, for subgroups `H ≤ L` there is an index-`p`
chain from `H` to `L`. -/
theorem exists_isIndexChain (hG : IsPGroup p G) (hHL : H ≤ L) :
    ∃ (t : ℕ) (K : Fin (t + 1) → Subgroup G), IsIndexChain p H L K := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rcases hHL.eq_or_lt with rfl | hlt
    · exact ⟨0, fun _ => H, rfl, rfl, fun i => i.elim0⟩
    · obtain ⟨M, hHM, hML⟩ := exists_le_covBy_of_lt hlt
      obtain ⟨t, K, hK⟩ := ih M hML.lt hHM
      exact ⟨t + 1, _, hK.snoc (isIndexStep_of_covBy hG hML)⟩

end IsPGroup

end Erdos1162
