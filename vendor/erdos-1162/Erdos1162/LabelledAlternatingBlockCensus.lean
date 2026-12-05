module

public import Erdos1162.NaturalAlternatingWreathCensus
public import Erdos1162.LabelledBlockWreathChart

/-!
# Census of transitive groups with a natural alternating block

Defines `transitiveMenuThrough n`, the number of transitive subgroups of `S_k` for all `k ≤ n`.
`labelled_alternating_block_census` bounds the number of transitive subgroups of `S_w` with a
minimal block of size at least five whose component contains the natural alternating group by
`(w+1)²·2·w!·2^{6w(⌊log₂ w⌋+1)²}` times `transitiveMenuThrough (w/5)·transitiveMenuThrough (2w/5)`,
using the menus for the block top and the compressed sign image.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter MulAction WreathProduct
open scoped BigOperators

/-- Count all labelled transitive actions through the displayed degree. -/
noncomputable def transitiveMenuThrough (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), Nat.card (transitiveSubgroups k)

theorem transitive_card_le_menu_through {s n : ℕ} (h : s ≤ n) :
    Nat.card (transitiveSubgroups s) ≤ transitiveMenuThrough n :=
  Finset.single_le_sum (f := fun k => Nat.card (transitiveSubgroups k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- The labelled natural alternating layer is controlled by two smaller
transitive menus, for the actual block top and the compressed sign image. -/
theorem labelled_alternating_block_census (w : ℕ) :
    Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val} ≤
      (w+1)^2 * 2*w.factorial*2^(6*w*(Nat.log 2 w+1)^2) *
        transitiveMenuThrough (w/5)*transitiveMenuThrough (2*w/5) := by
  classical
  let Width := {a : Fin (w+1) × Fin (w+1) //
    5 ≤ a.1.val ∧ 2 ≤ a.2.val ∧ a.1.val*a.2.val = w}
  let Local (a : Width) := {P : Subgroup (Perm (Fin a.val.1.val)) //
    alternatingGroup (Fin a.val.1.val) ≤ P}
  let Top (a : Width) := transitiveSubgroups a.val.2.val
  let Relabel (a : Width) := Fin w ≃ Fin a.val.1.val × Fin a.val.2.val
  let Rows (a : Width) (P : Local a) (Q : Top a) :=
    {H : Subgroup (WreathProduct P.val Q.val (Fin a.val.2.val)) //
      WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)}
  let Chart := Σ a : Width, Σ P : Local a, Σ Q : Top a, Relabel a × Rows a P Q
  let X := {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}
  have encode (U : X) : ∃ A : Chart,
      A.2.2.2.2.val.map (numberedWreathPermHom _ _ A.2.2.2.1) = U.val.val := by
    obtain ⟨ht,x,D,hD,hdeg,hP⟩ := U.property
    let := ht
    have hChart := hD.exists_locallyFull_fin_wreath_chart
    obtain ⟨H,hQ,hF,e,hE,_⟩ := hChart
    let r := Nat.card D
    let s := Nat.card (blockSystem U.val.val D)
    have hs : 2 ≤ s := hD.two_le_card_blockSystem
    have hprod : r*s = w := by simpa only [Nat.card_fin] using hD.card_mul_card_blockSystem
    have hrw : r < w+1 := by simpa only [Nat.card_fin] using Nat.lt_succ_of_lt hD.card_lt_card
    have hsw : s < w+1 := by
      simpa only [Nat.card_fin] using Nat.lt_succ_of_lt hD.card_blockSystem_lt_card
    let a : Width := ⟨⟨⟨r,hrw⟩,⟨s,hsw⟩⟩,hdeg,hs,hprod⟩
    let P : Local a := ⟨hD.finBaseGroup,hP⟩
    let Q : Top a := ⟨hD.finTopGroup,hD.finTopGroup_pretransitive⟩
    have htop : Function.Surjective (rightHom.comp H.subtype) := by
      intro q
      have hq : q ∈ H.map rightHom := hQ ▸ Subgroup.mem_top q
      obtain ⟨u,hu,he⟩ := hq
      exact ⟨⟨u,hu⟩,he⟩
    exact ⟨⟨a,P,Q,e,H,hF,htop⟩,hE⟩
  let f (U : X) := (encode U).choose
  let recover (A : Chart) : Subgroup (Perm (Fin w)) :=
    A.2.2.2.2.val.map (numberedWreathPermHom _ _ A.2.2.2.1)
  have hf : Function.Injective f := by
    intro U V he
    have h := congrArg recover he
    change recover (f U) = recover (f V) at h
    have hu : recover (f U) = U.val.val := (encode U).choose_spec
    have hv : recover (f V) = V.val.val := (encode V).choose_spec
    exact Subtype.ext (Subtype.ext (hu.symm.trans (h.trans hv)))
  let B := 2^(6*w*(Nat.log 2 w+1)^2)*transitiveMenuThrough (2*w/5)
  let T := transitiveMenuThrough (w/5)
  have hrow (a : Width) (P : Local a) (Q : Top a) : Nat.card (Rows a P Q) ≤ B := by
    let : IsPretransitive Q.val (Fin a.val.2.val) := Q.property
    obtain ⟨t,ht,h⟩ := card_natural_alternating_wreath_le_compressed_menu a.property.1
      (show 0 < a.val.2.val from lt_of_lt_of_le (by decide) a.property.2.1) P.val Q.val P.property
    have hp := a.property.2.2
    have h5 : 5*t ≤ 2*w := (Nat.mul_le_mul_left 5 (Finset.mem_Icc.mp ht).2).trans (by
      nlinarith only [hp,Nat.mul_le_mul_right a.val.2.val a.property.1])
    have hhi : t ≤ 2*w/5 := (Nat.le_div_iff_mul_le (by decide : 0<5)).mpr (by rwa [mul_comm])
    exact h.trans (Nat.mul_le_mul_left _ (transitive_card_le_menu_through hhi)) |>.trans_eq (by
      dsimp [B]
      rw [hp])
  have hTop (a : Width) : Nat.card (Top a) ≤ T := by
    have hmul : a.val.2.val*5 ≤ w := calc
      _ = 5*a.val.2.val := Nat.mul_comm ..
      _ ≤ a.val.1.val*a.val.2.val := Nat.mul_le_mul_right _ a.property.1
      _ = w := a.property.2.2
    exact transitive_card_le_menu_through ((Nat.le_div_iff_mul_le (by decide : 0<5)).mpr hmul)
  have hRelabel (a : Width) : Nat.card (Relabel a) = w.factorial := by
    let e : (Fin a.val.1.val × Fin a.val.2.val) ≃ Fin w :=
      finProdFinEquiv.trans (finCongr a.property.2.2)
    exact (Nat.card_congr ((Equiv.refl (Fin w)).equivCongr e)).trans
      (by rw [Nat.card_perm,Nat.card_fin])
  have hLocal (a : Width) : Nat.card (Local a) ≤ 2 := by
    let r := a.val.1.val
    have hr : 5 ≤ r := a.property.1
    let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let A := alternatingGroup (Fin r)
    let enc (P : Local a) := decide (P.val = A)
    have hi : Function.Injective enc := by
      intro P Q he
      have heq : P.val = A ↔ Q.val = A := by simpa only [enc,decide_eq_decide] using he
      have alt (P : Local a) : P.val = A ∨ P.val = ⊤ := by
        have hd := Subgroup.index_dvd_of_le P.property
        rw [alternatingGroup.index_eq_two (α := Fin r)] at hd
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with ho | ho
        · exact Or.inr (Subgroup.index_eq_one.mp ho)
        · exact Or.inl (Perm.eq_alternatingGroup_of_index_eq_two ho)
      apply Subtype.ext
      rcases alt P with hp | hp
      · exact hp.trans (heq.mp hp).symm
      · rcases alt Q with hq | hq
        · exact (heq.mpr hq).trans hq.symm
        · exact hp.trans hq.symm
    simpa [Nat.card_eq_fintype_card (α := Bool)] using Nat.card_le_card_of_injective enc hi
  let : Fintype Width := Fintype.ofFinite _
  let (a : Width) : Fintype (Local a) := Fintype.ofFinite _
  let (a : Width) : Fintype (Top a) := Fintype.ofFinite _
  have hWidth : Nat.card Width ≤ (w+1)^2 := by
    simpa only [Nat.card_prod,Nat.card_fin,pow_two] using
      (Finite.card_subtype_le (fun a : Fin (w+1) × Fin (w+1) =>
        5 ≤ a.1.val ∧ 2 ≤ a.2.val ∧ a.1.val*a.2.val = w))
  apply (Nat.card_le_card_of_injective f hf).trans
  dsimp only [Chart]
  simp only [Nat.card_sigma,Nat.card_prod]
  calc
    _ ≤ ∑ a : Width, ∑ P : Local a, ∑ _ : Top a, w.factorial * B := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro P _
      apply Finset.sum_le_sum
      intro Q _
      rw [hRelabel]
      exact Nat.mul_le_mul_left _ (hrow a P Q)
    _ ≤ ∑ _ : Width, 2*(T*(w.factorial*B)) := by
      apply Finset.sum_le_sum
      intro a _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,Nat.cast_id]
      exact Nat.mul_le_mul (hLocal a) (Nat.mul_le_mul_right _ (hTop a))
    _ = Nat.card Width*(2*(T*(w.factorial*B))) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,Nat.cast_id]
    _ ≤ (w+1)^2 * (2*(T*(w.factorial*B))) := Nat.mul_le_mul_right _ hWidth
    _ = _ := by dsimp [T,B]; ring

end Erdos1162

/-- info: 'Erdos1162.labelled_alternating_block_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.labelled_alternating_block_census
