module

public import Erdos1162.BoundedWreathOrbitComparison
public import Erdos1162.MixedBlockComparison
public import Erdos1162.LabelledBlockWreathChart
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Bounded fibre wreath comparison from commutative steps

Assuming the commutative wreath orbit step, `bounded_fibre_wreath_comparison_of_commutative_steps`
gives, for each block-size bound `R`, a constant `M > 0` valid for all sufficiently large degrees
`w`. If `U` is transitive of degree `w`, has a minimal block of size at most `R` and satisfies
`M · rank U ≤ w`, some group `L` on `⌊w/2⌋` labels satisfies
`|OrbitQuotientMap J U| ≤ 2^⌊w(b+w)/1024⌋ · |OrbitQuotientMap J L|` for every exterior group
`J ≤ S_b`.
-/

public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter MulAction WreathProduct
open scoped Pointwise

/-- The bounded-order comparison on actual compressed ranges supplies the
half-width row for a literal minimal block of bounded fibre degree. -/
theorem bounded_fibre_wreath_comparison_of_commutative_steps
    (hComm : BoundedCommutativeWreathOrbitStep) : BoundedFibreWreathComparison := by
  intro R
  obtain ⟨M₀,hM₀,hW⟩ :=
    bounded_wreath_orbit_comparison hComm R.factorial 1024 (Nat.factorial_pos R) (by decide)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hW
  let M := M₀*(R+1)
  refine ⟨M,Nat.mul_pos hM₀ (Nat.succ_pos _),?_⟩
  filter_upwards [eventually_ge_atTop ((R+1)*S)] with w hw
  intro U _ x D hD hR hRank
  let r := Nat.card D
  let s := Nat.card (blockSystem U D)
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hD.card_mul_card_blockSystem
  have hr : 2 ≤ r := hD.two_le_card
  have hs : 2 ≤ s := hD.two_le_card_blockSystem
  have hwidth : w ≤ (R+1)*s := hprod ▸ Nat.mul_le_mul_right _ (hR.trans (Nat.le_succ _))
  have hsS : S ≤ s := Nat.le_of_mul_le_mul_left (hw.trans hwidth) (Nat.succ_pos R)
  have hcost : M₀*Group.rank U ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos R)
    calc
      (R+1)*(M₀*Group.rank U) = M*Group.rank U := by dsimp [M]; ring
      _ ≤ w := hRank
      _ ≤ (R+1)*s := hwidth
  have hOrder : Nat.card hD.finBaseGroup ≤ R.factorial := by
    rw [hD.card_finBaseGroup]
    exact (inducedGroup (stabilizer U D) D).card_le_card_group.trans
      (by rw [Nat.card_perm]; exact Nat.factorial_le hR)
  let P := hD.finBaseGroup
  let Q := hD.finTopGroup
  obtain ⟨A,hTop,hFull,e,hdecode,hRankA⟩ := hD.exists_locallyFull_fin_wreath_chart
  have hρ : Function.Surjective (rightHom.comp A.subtype) := by
    intro q
    have hq : q ∈ A.map rightHom := hTop ▸ Subgroup.mem_top q
    obtain ⟨a,ha,he⟩ := hq
    exact ⟨⟨a,ha⟩,he⟩
  have hRankL : M₀*Group.rank A ≤ s := by simpa only [hRankA] using hcost
  let dec := numberedWreathPermHom P Q e
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  let : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (by omega)
  have hdec : Function.Injective dec :=
    e.symm.permCongrHom.injective.comp WreathProduct.toPerm_injective
  let eSrc : A ≃* U :=
    (A.equivMapOfInjective dec hdec).trans (MulEquiv.subgroupCongr hdecode)
  have hhalf : s ≤ w/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right s hr).trans_eq hprod
  let i : Fin s ↪ Fin (w/2) := Fin.castLEEmb hhalf
  let f : Q →* Perm (Fin (w/2)) := (Perm.viaEmbeddingHom i).comp Q.subtype
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp Q.subtype_injective
  refine ⟨f.range,fun b J => ?_⟩
  have h := hS s hsS A P Q hD.finTopGroup_pretransitive hOrder A.subtype
    A.subtype_injective hρ hFull hRankL b J
  rw [orbit_quotient_maps_congr J eSrc,orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  have hsw : s ≤ w := hhalf.trans (Nat.div_le_self _ _)
  have he : s*(s+b)/1024 ≤ w*(b+w)/1024 :=
    Nat.div_le_div_right (Nat.mul_le_mul hsw (by omega))
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))

end Erdos1162

/-- info: 'Erdos1162.bounded_fibre_wreath_comparison_of_commutative_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_fibre_wreath_comparison_of_commutative_steps
