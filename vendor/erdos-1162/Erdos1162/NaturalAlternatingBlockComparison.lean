module

public import Erdos1162.NumberedGroup
public import Erdos1162.LargeOrbitRecurrence
public import Erdos1162.MinimalBlock
public import Erdos1162.OriginalBlockQuotientCover
public import Erdos1162.SemisimpleCenterlessLifts
import Erdos1162.AbelianOrbitBudget
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Comparison for blocks with natural alternating components

For `w ≥ 5`, `natural_alternating_automorphism_card_le` bounds `|Aut(A_w)|` by `(w!)^4`, and
`naturalAlternatingSignKerEquiv` identifies the sign kernel of a faithful action containing `A_w`
with `A_w`. For a transitive group with a minimal block of size `r ≥ 5`,
`alternating_block_compression_kernel` gives a product of at most one `A_r` factor per block when
the component map has kernel isomorphic to `A_r`. If the component contains `A_r`,
`alternating_block_quotient_maps_le` gives a comparator on at most half the labels, yielding
`natural_alternating_block_comparison`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open LabelledBlockSystem WreathProduct

theorem natural_alternating_automorphism_card_le {w : ℕ} (hw : 5 ≤ w) :
    Nat.card (MulAut (alternatingGroup (Fin w))) ≤ w.factorial^4 := by
  classical
  let A := alternatingGroup (Fin w)
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin w := ⟨0,by omega⟩
  let r := finRotate w
  let s := Equiv.swap x (r x)
  have hgen : Subgroup.closure ({r,s} : Set (Perm (Fin w))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) x
  have hrank : Group.rank (Perm (Fin w)) ≤ 2 := by
    have h := Group.rank_le (S := {r,s}) (by simpa using hgen)
    exact h.trans ((Finset.card_insert_le ..).trans (by simp))
  have hrankA : Group.rank A ≤ 4 := by
    have h := A.rank_le_index_mul_rank
    rw [show A.index = 2 from alternatingGroup.index_eq_two] at h
    omega
  obtain ⟨T,hT,hgenT⟩ := Group.rank_spec A
  let f (g : MulAut A) (x : T) : A := g x
  have hi : Function.Injective f := by
    intro g h he
    have hgh : g.toMonoidHom = h.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense hgenT (fun a ha => congrFun he ⟨a,ha⟩)
    exact MulEquiv.ext fun a => DFunLike.congr_fun hgh a
  calc
    _ ≤ Nat.card A ^ Group.rank A := by
      simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe,hT] using
        Nat.card_le_card_of_injective f hi
    _ ≤ w.factorial^4 := by
      have hA : Nat.card A ≤ w.factorial := by
        simpa only [Nat.card_perm,Nat.card_fin] using A.card_le_card_group
      exact (Nat.pow_le_pow_left hA _).trans (Nat.pow_le_pow_right (Nat.factorial_pos _) hrankA)

section Sign

variable {G : Type} [Group G] {r : ℕ}

/-- The sign of a labelled action, with codomain its actual image. -/
abbrev naturalAlternatingSign (g : G →* Perm (Fin r)) := (Perm.sign.comp g).rangeRestrict

theorem naturalAlternatingSign_card_le_two (g : G →* Perm (Fin r)) :
    Nat.card (Perm.sign.comp g).range ≤ 2 := by
  have h := (Perm.sign.comp g).range.card_le_card_group
  rwa [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at h

/-- A faithful action containing the natural alternating group has exactly
that group as its sign kernel. -/
noncomputable def naturalAlternatingSignKerEquiv (g : G →* Perm (Fin r))
    (hg : Function.Injective g) (ha : alternatingGroup (Fin r) ≤ g.range) :
    (naturalAlternatingSign g).ker ≃* alternatingGroup (Fin r) := by
  let f : (naturalAlternatingSign g).ker →* alternatingGroup (Fin r) := {
    toFun := fun k => ⟨g k.val, Perm.mem_alternatingGroup.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp k.property))⟩
    map_one' := Subtype.ext (map_one g)
    map_mul' := fun a b => Subtype.ext (map_mul g a.val b.val) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (hg (congrArg Subtype.val he))
  · intro a
    obtain ⟨u,hu⟩ := ha a.property
    have hk : u ∈ (naturalAlternatingSign g).ker := by
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      change Perm.sign (g u) = 1
      rw [hu]
      exact Perm.mem_alternatingGroup.mp a.property
    exact ⟨⟨u,hk⟩,Subtype.ext hu⟩

end Sign

/-- The actual sign compression kernel is a product of at most one
alternating factor per block. -/
theorem alternating_block_compression_kernel {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hdeg : 5 ≤ Nat.card B) {T : Type} [Group T]
    (φ : inducedGroup (stabilizer U B) B →* T)
    (eK : φ.ker ≃* alternatingGroup (Fin (Nat.card B))) :
    ∃ t ≤ Nat.card (blockSystem U B), Nonempty
      (((WreathProduct.map φ).comp
          (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _))).ker
        ≃* (Fin t → alternatingGroup (Fin (Nat.card B)))) := by
  classical
  let r := Nat.card B
  let A := alternatingGroup (Fin r)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using hdeg)
  let : IsCenterless A := ⟨alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)⟩
  let K : DirectPowerDecomposition φ.ker := {
    n := 1
    n_pos := by decide
    T := A
    equiv := eK.trans (MulEquiv.piUnique (fun _ : Fin 1 => ↥A)).symm }
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hfull := hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding
    (Classical.arbitrary _)
  obtain ⟨t,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ K
  refine ⟨t,?_,⟨e⟩⟩
  let f (g : ((WreathProduct.map φ).comp ρ).ker) (i : blockSystem U B) :=
    eK (WreathProduct.kernelCoordinate ρ φ i g)
  have hf : Function.Injective f := by
    intro g h he
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    exact eK.injective (congrFun he i)
  have hc := (Nat.card_congr e.toEquiv).symm.trans_le (Nat.card_le_card_of_injective f hf)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fun] at hc
  let : Nontrivial A := (inferInstance : IsSimpleGroup A).toNontrivial
  exact (Nat.pow_le_pow_iff_right (show 1 < Nat.card A from Finite.one_lt_card)).mp hc

/-- The sign-compressed image of an actual alternating or symmetric
component is a comparator on at most half the original labels. -/
theorem alternating_block_quotient_maps_le {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hdeg : 5 ≤ Nat.card B)
    (ha : alternatingGroup (Fin (Nat.card B)) ≤
      numberedGroup (inducedGroup (stabilizer U B) B) (Finite.equivFin B)) :
    ∃ L : Subgroup (Perm (Fin (w/2))), ∀ b (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (2^Nat.card (blockSystem U B)*(1+b*(b+1)*(Nat.card B).factorial^4)^Nat.card (blockSystem U B)) *
          Nat.card (OrbitQuotientMap J L) := by
  classical
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  let A := alternatingGroup (Fin r)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using hdeg)
  let : IsCenterless A := ⟨alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)⟩
  let g := numberedPermHom (inducedGroup (stabilizer U B) B) (Finite.equivFin B)
  let φ := naturalAlternatingSign g
  let M := (Perm.sign.comp g).range
  have hM : Nat.card M ≤ 2 := naturalAlternatingSign_card_le_two g
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let E := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' E
  have hker : π.ker = E := QuotientGroup.ker_mk' E
  obtain ⟨t,ht,⟨e⟩⟩ := alternating_block_compression_kernel U hB hdeg φ
    (naturalAlternatingSignKerEquiv g (numberedPermHom_injective (e := Finite.equivFin B)) ha)
  let F (_ : Fin t) : Type := A
  let ef : π.ker ≃* ∀ i, F i := (MulEquiv.subgroupCongr hker).trans e
  let α := M × blockSystem U B
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hα : Nat.card α ≤ w/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    calc
      Nat.card α*2 = (Nat.card M*2)*s := by rw [Nat.card_prod,Nat.mul_right_comm]
      _ ≤ r*s := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right 2 hM).trans (show 2*2 ≤ r from (by decide : 4≤5).trans hdeg))
      _ = w := hprod
  let i : α ↪ Fin (w/2) := (Finite.equivFin α).toEmbedding.trans (Fin.castLEEmb hα)
  let η : (U ⧸ E) →* Perm α :=
    (WreathProduct.toPerm M (inducedGroup U (blockSystem U B)) (blockSystem U B) M).comp
      (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ))
  have hη : Function.Injective η := WreathProduct.toPerm_injective.comp
    (QuotientGroup.kerLift_injective ((WreathProduct.map φ).comp ρ))
  let f : (U ⧸ E) →* Perm (Fin (w/2)) := (Perm.viaEmbeddingHom i).comp η
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp hη
  refine ⟨f.range,fun b J => ?_⟩
  have h := orbitQuotientMap_le_semisimple_centerless_kernel J π (QuotientGroup.mk'_surjective E)
    F ef (fun _ => inferInstance) (fun _ => inferInstance) (r.factorial^4)
      (fun _ => natural_alternating_automorphism_card_le hdeg)
  rw [Fintype.card_fin,orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht)
    (Nat.pow_le_pow_right (by positivity) ht)))

/-- An actual minimal block of degree at least five whose component
contains the natural alternating group. -/
def HasNaturalAlternatingBlock (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    let := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧
      5 ≤ Nat.card B ∧ alternatingGroup (Fin (Nat.card B)) ≤
        numberedGroup (inducedGroup (stabilizer U B) B) (Finite.equivFin B)

/-- The natural alternating block comparison has the same uniform half-width
budget as the large-orbit recurrence. -/
theorem natural_alternating_block_comparison :
    LargeTransitiveComparisonFor HasNaturalAlternatingBlock := by
  classical
  filter_upwards [eventually_ge_atTop (2^20 : ℕ)] with w hw
  intro b U _ hU
  obtain ⟨h,x,B,hB,hr,ha⟩ := hU
  let := h
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  let n := b+w
  let l := Nat.log 2 n+1
  obtain ⟨L,hL⟩ := alternating_block_quotient_maps_le U hB hr ha
  refine ⟨L,fun J => (hL b J).trans (Nat.mul_le_mul_right _ ?_)⟩
  have hrs : r*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hₛ : 2 ≤ s := hB.two_le_card_blockSystem
  have hrn : r ≤ n := (show r ≤ w by nlinarith only [hrs,Nat.mul_le_mul_left r hₛ]).trans
    (Nat.le_add_left ..)
  have hn : 2^20 ≤ n := hw.trans (Nat.le_add_left ..)
  have hl : n ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have hf : r.factorial ≤ 2^(l*r) := by
    rw [pow_mul]
    exact r.factorial_le_pow.trans (Nat.pow_le_pow_left (hrn.trans hl) _)
  have hb : b*(b+1) ≤ 2^(2*l) := by
    rw [mul_comm 2,pow_mul,pow_two]
    exact Nat.mul_le_mul ((show b ≤ n by dsimp [n]; omega).trans hl)
      ((show b+1 ≤ n by dsimp [n]; omega).trans hl)
  have hbody : 1+b*(b+1)*r.factorial^4 ≤ 2^(1+(4*r+2)*l) := by
    have he : b*(b+1)*r.factorial^4 ≤ 2^((4*r+2)*l) := by
      apply (Nat.mul_le_mul hb (Nat.pow_le_pow_left hf 4)).trans_eq
      rw [← pow_mul,← pow_add]
      congr 1
      ring
    rw [pow_add,pow_one,two_mul]
    exact Nat.add_le_add (Nat.succ_le_of_lt (Nat.two_pow_pos _)) he
  have hcost : 2^s*(1+b*(b+1)*r.factorial^4)^s ≤ 2^((2+(4*r+2)*l)*s) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbody s)).trans_eq
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  have hl4 : 4 ≤ l := by
    have he : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
      ((by decide : (2:ℕ)^3 ≤ 2^20).trans hn)
    dsimp [l]
    omega
  have hlog : 2000*l^2 ≤ n := log_square_le_of_large hn
  have hlinear : 6144*l ≤ n := by
    nlinarith only [hlog,Nat.mul_le_mul_right l hl4,Nat.zero_le l]
  have hloc : 2+(4*r+2)*l ≤ 6*r*l := by
    have hr' : 5 ≤ r := hr
    nlinarith only [hl4,Nat.mul_le_mul_right l hr']
  have hbit : 1024*((2+(4*r+2)*l)*s) ≤ w*n := by
    apply (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_right s hloc)).trans
    rw [← hrs]
    convert Nat.mul_le_mul_right (r*s) hlinear using 1 <;> ring
  change 2^s*(1+b*(b+1)*r.factorial^4)^s ≤ 2^(w*n/1024)
  exact hcost.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_div_iff_mul_le (by decide : 0<1024)).mpr (by rwa [mul_comm])))

end Erdos1162

/-- info: 'Erdos1162.natural_alternating_block_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_alternating_block_comparison
