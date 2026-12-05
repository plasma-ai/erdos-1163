module

public import Erdos1162.QuotientLogarithms
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.NormNum

/-!
# Unit packet from a normal lift in the regular45 tiny case

For normal subgroups `N ≤ C ≤ B` of a finite group `U` with `[B, U] ≤ C` and `|C| ≤ 256 |N|`, and an
element `z` with every `[z, u]` in `C`, if the image of `B ⊔ ⟨z⟩` in `U / N` has centralizer of
order at most `256` whenever `B ⊔ ⟨z⟩` is normal, then `U / N` has a normal `F` with
`commutatorLog F + centralizerLog F ≤ 16` and `centralizerLog F ≤ 8`
(`regular45_tiny_packet_of_normal_lift`).
-/

public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162.BinaryNormalF

/-- A normal displacement bound for the interval subgroup and one lift gives
an ambient commutator bound in the original quotient. -/
theorem regular45_tiny_packet_of_normal_lift {U : Type*} [Group U] [Finite U]
    (N B C : Subgroup U) [N.Normal] [B.Normal] [C.Normal] (z : U)
    (hNC : N ≤ C) (hCB : C ≤ B) (hBcomm : ⁅B, (⊤ : Subgroup U)⁆ ≤ C)
    (hzcomm : ∀ u : U, ⁅z, u⁆ ∈ C) (hCcard : Nat.card C ≤ Nat.card N * 256)
    (hcenter : (B ⊔ Subgroup.zpowers z).Normal → Nat.card (Subgroup.centralizer
      (((B ⊔ Subgroup.zpowers z).map (QuotientGroup.mk' N) : Subgroup (U ⧸ N)) :
        Set (U ⧸ N))) ≤ 256) :
    ∃ F : Subgroup (U ⧸ N), F.Normal ∧
      commutatorLog F + centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  let p := QuotientGroup.mk' C
  have hzCenter : p z ∈ Subgroup.center (U ⧸ C) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective C y
    have h : p ⁅z,u⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (hzcomm u)
    rw [map_commutatorElement] at h
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  have hzPow : ⁅Subgroup.zpowers z, (⊤ : Subgroup U)⁆ ≤ C := by
    rw [← QuotientGroup.ker_mk' C, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective C),
      Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top, Subgroup.centralizer_univ,
      MonoidHom.map_zpowers, Subgroup.zpowers_le]
    exact hzCenter
  let D := B ⊔ Subgroup.zpowers z
  have hDcomm : ⁅D, (⊤ : Subgroup U)⁆ ≤ C := by
    rw [show D = B ⊔ Subgroup.zpowers z from rfl, Subgroup.commutator_sup_right]
    exact sup_le hBcomm hzPow
  have hCD : C ≤ D := hCB.trans le_sup_left
  let : D.Normal := Subgroup.commutator_top_right_le_iff.mp (hDcomm.trans hCD)
  let q := QuotientGroup.mk' N
  let F := D.map q
  have hFnormal : F.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  have hFcomm : ⁅F, (⊤ : Subgroup (U ⧸ N))⁆ ≤ C.map q := by
    rw [show F = D.map q from rfl, ← Subgroup.map_top_of_surjective q
      (QuotientGroup.mk'_surjective N), ← Subgroup.map_commutator]
    exact Subgroup.map_mono hDcomm
  have hmul := N.relIndex_mul_card (K := C)
  have hidx : N.relIndex C = Nat.card (C.map q) := by
    rw [← Subgroup.relIndex_ker, show q.ker = N from QuotientGroup.ker_mk' N]
  rw [hidx, inf_eq_left.mpr hNC] at hmul
  have hCmap : Nat.card (C.map q) ≤ 256 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := N))
    rw [hmul, Nat.mul_comm]
    exact hCcard
  have hd : commutatorLog F ≤ (8 : ℕ) :=
    (commutatorLog_le_iff F 8).mpr ((Subgroup.card_le_of_le hFcomm).trans hCmap)
  have hc : centralizerLog F ≤ (8 : ℕ) :=
    (centralizerLog_le_iff F 8).mpr (hcenter (inferInstanceAs D.Normal))
  rw [Nat.cast_ofNat] at hd hc
  exact ⟨F,hFnormal,(add_le_add hd hc).trans (by norm_num),hc⟩

end Erdos1162.BinaryNormalF
