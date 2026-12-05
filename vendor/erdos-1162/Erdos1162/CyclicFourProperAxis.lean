module

public import Erdos1162.CyclicFourSupportRecovery
import all Erdos1162.BinaryDegreeFourPriority
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper and full axes of cyclic four-point orbits

A cyclic transitive four-point orbit has either a nontrivial local kernel (proper axis) or a trivial
local kernel (full axis). `cyclic_four_proper_axis_even_polynomial` gives every even
inverse-polynomial forward bound for proper axes, and `cyclic_four_full_axis_exterior_epimorphism`
gives a surjection from the exterior group onto `ℤ/4` on a full axis. For `H ≤ S_n` with a cyclic
transitive four-point orbit, no proper axis and no large packet,
`cyclic_four_full_axis_small_residual` gives a full axis and
`0 < |regularCyclicFourSupports H| < 64 (Nat.log 2 n + 1)`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

/-- The link from a cyclic four-point action to its exterior uses a
proper quotient of the local group. -/
def HasCyclicFourProperAxis {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 4)), (IsPretransitive U (Fin 4) ∧ IsCyclic U) ∧
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥

/-- A cyclic four-point orbit with no nontrivial local element acting
trivially on the exterior. Its graph map uses the full cyclic group. -/
def HasCyclicFourFullAxis {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 4)), (IsPretransitive U (Fin 4) ∧ IsCyclic U) ∧
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = ⊥

theorem hasCyclicTransitiveOrbit_four_iff_axes {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    HasCyclicTransitiveOrbit 4 H ↔ HasCyclicFourProperAxis H ∨ HasCyclicFourFullAxis H := by
  constructor
  · rintro ⟨U,hU,u,hu⟩
    by_cases h : localKernel H u U = ⊥
    · exact Or.inr ⟨U,hU,u,hu,h⟩
    · exact Or.inl ⟨U,hU,u,hu,h⟩
  · rintro (⟨U,hU,u,hu,_⟩ | ⟨U,hU,u,hu,_⟩)
    all_goals exact ⟨U,hU,u,hu⟩

/-- A fixed local kernel lets us recover the original subgroup from a
compression onto any faithful two-label action of the quotient. -/
private theorem card_four_fixed_axis_le {b : ℕ} (u : Fin 4 ↪ Fin (b+4))
    (U : Subgroup (Perm (Fin 4))) (N : Subgroup U) [N.Normal]
    (hQ : Nat.card (U ⧸ N) ≤ 2) :
    Nat.card {H : {K // InducesLocalAction K u U} // localKernel H.val u U = N} ≤
      Nat.card (Subgroup (Perm (Fin (b+2)))) := by
  let Q := U ⧸ N
  let j := (Finite.equivFin Q).toEmbedding.trans (Fin.castLEEmb hQ)
  let q : Q →* Perm (Fin 2) := (Perm.viaEmbeddingHom j).comp (MulAction.toPermHom Q Q)
  have hq : Function.Injective q :=
    (Perm.viaEmbeddingHom_injective j).comp MulAction.toPerm_injective
  let G := Perm (Fin b)
  let F : G × U →* G × Q := (MonoidHom.id G).prodMap (QuotientGroup.mk' N)
  let i : Fin 2 ↪ Fin (b+2) := Fin.castLEEmb (by omega)
  let C : G × Q →* Perm (Fin (b+2)) :=
    (supportAction i q.range).comp ((MonoidHom.id G).prodMap q.rangeRestrict)
  have hC : Function.Injective C := by
    intro x y hxy
    have he := supportAction_injective i q.range hxy
    exact Prod.ext (congrArg (fun z : G × q.range => z.1) he)
      (hq (congrArg (fun z : G × q.range => z.2.val) he))
  let E := inducedLocalActionEquiv u U
  let X := {H : {K // InducesLocalAction K u U} // localKernel H.val u U = N}
  let source (H : X) : Subgroup (G × U) := (E.symm H.val).2.val
  have recover (H : X) : H.val.val = (source H).map (supportAction u U) := by
    rw [← inducedLocalActionEquiv_apply_subgroup u U (E.symm H.val),show
      inducedLocalActionEquiv u U (E.symm H.val) = H.val from E.apply_symm_apply H.val]
  have hker (H : X) : F.ker ≤ source H := by
    have hN : (source H).goursatSnd = N := by
      have h := inducedLocalActionEquiv_localKernel u U (E.symm H.val)
      change localKernel (E (E.symm H.val)).val u U = _ at h
      rw [Equiv.apply_symm_apply,H.property] at h
      exact h.symm
    rintro ⟨g,l⟩ h
    have hh : (g,QuotientGroup.mk' N l) = (1,1) := MonoidHom.mem_ker.mp h
    have hg : g = 1 := congrArg Prod.fst hh
    have hl : l ∈ N := (QuotientGroup.eq_one_iff l).mp (congrArg Prod.snd hh)
    subst g
    exact Subgroup.mem_goursatSnd.mp (hN.symm ▸ hl)
  let code (H : X) := ((source H).map F).map C
  have hi : Function.Injective code := by
    intro H K h
    have hv := congrArg (Subgroup.comap F) (Subgroup.map_injective hC h)
    rw [Subgroup.comap_map_eq_self (hker H),Subgroup.comap_map_eq_self (hker K)] at hv
    exact Subtype.ext (Subtype.ext ((recover H).trans (hv ▸ (recover K).symm)))
  exact Nat.card_le_card_of_injective code hi

private theorem card_four_proper_axes_le (b : ℕ) (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] [IsCyclic U] :
    Nat.card {H : Subgroup (Perm (Fin (b+4))) // ∃ u,
        InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥} ≤
      (b+4).descFactorial 4 * (Nat.card {N : Subgroup U // N ≠ ⊥} *
        Nat.card (Subgroup (Perm (Fin (b+2))))) := by
  classical
  let : CommGroup U := IsCyclic.commGroup
  have hU := BinaryNormalF.degreeFour_card_eq_four_of_commutative U
  let A := {N : Subgroup U // N ≠ ⊥}
  let T (u : Fin 4 ↪ Fin (b+4)) (N : A) :=
    {H : {K // InducesLocalAction K u U} // localKernel H.val u U = N.val}
  let X := {H : Subgroup (Perm (Fin (b+4))) // ∃ u,
    InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥}
  let mark (H : X) : Σ u : Fin 4 ↪ Fin (b+4), Σ N : A, T u N :=
    ⟨H.property.choose,⟨localKernel H.val H.property.choose U,H.property.choose_spec.2⟩,
      ⟨H.val,H.property.choose_spec.1⟩,rfl⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ u : Fin 4 ↪ Fin (b+4), Σ N : A, T u N => z.2.2.val.val) h)
  have hN (N : A) : Nat.card (U ⧸ N.val) ≤ 2 := by
    have hmin := N.val.one_lt_card_iff_ne_bot.mpr N.property
    have hprod := N.val.card_eq_card_quotient_mul_card_subgroup
    rw [hU] at hprod
    nlinarith only [hprod,Nat.mul_le_mul_left (Nat.card (U ⧸ N.val)) (show 2 ≤ Nat.card N.val by omega)]
  let : Fintype A := Fintype.ofFinite _
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin 4 ↪ Fin (b+4), ∑ _ : A, Nat.card (Subgroup (Perm (Fin (b+2)))) := by
      apply Finset.sum_le_sum
      intro u _
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun N _ => card_four_fixed_axis_le u U N.val (hN N)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,
        Fintype.card_fin,← Nat.card_eq_fintype_card (α := A)]
      rfl

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem cyclic_four_proper_axis_ratio_le (b : ℕ) (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] [IsCyclic U] :
    subgroupFamilyRatio (b+4) (fun H => ∃ u, InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥) ≤
      (64*(2:ℝ)^(1/2:ℝ)*(Nat.card {N : Subgroup U // N ≠ ⊥}:ℝ)) *
        ((b+5:ℕ):ℝ)^6*(2:ℝ)^(-((b+2:ℕ):ℝ)/4)*totalRatio (b+2) := by
  let n := b+4
  let m := b+2
  let D : ℝ := Nat.card {N : Subgroup U // N ≠ ⊥}
  let V : ℝ := Nat.card (Subgroup (Perm (Fin m)))
  have hd : (n.descFactorial 4 : ℝ) = (m.descFactorial 2 : ℝ)*(n.descFactorial 2 : ℝ) := by
    exact_mod_cast (show n.descFactorial 4 = m.descFactorial 2*n.descFactorial 2 by
      simpa [n,m] using (Nat.descFactorial_mul_descFactorial
        (n := b+4) (k := 2) (m := 4) (by decide)).symm)
  have hmark : ((m.descFactorial 2 : ℕ) : ℝ) ≤ (((n+1:ℕ):ℝ)^2) := by
    exact_mod_cast (Nat.descFactorial_le_pow m 2).trans
      (Nat.pow_le_pow_left (show m ≤ n+1 by dsimp [m,n]; omega) _)
  have hpoint : ((m+2).descFactorial 2:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark (m+2) ≤
      (4*(2:ℝ)^(1/2:ℝ))*(2*(((n+1:ℕ):ℝ)))^4*(2:ℝ)^(-((m:ℕ):ℝ)/4) := by
    have hpow : ((1:ℝ)+1)/4 = (1/2:ℝ) := by norm_num
    have hrate : -((1:ℝ)/4)*m = -((m:ℕ):ℝ)/4 := by ring
    simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.cast_one,hpow,hrate,← Nat.cast_succ,
      show m+2 = n by rfl] using benchmark_pointing_le m 2
  have hV : totalRatio m = V/subgroupCountBenchmark m := by simp [subgroupFamilyRatio,V]
  have hVpos : 0 ≤ totalRatio m := familyRatio_nonneg _ _
  have hBpos := subgroupCountBenchmark_pos n
  have hMpos := subgroupCountBenchmark_pos m
  rw [subgroupFamilyRatio]
  calc
    _ ≤ ((n.descFactorial 4 : ℝ)*(D*V))/subgroupCountBenchmark n := by
      apply div_le_div_of_nonneg_right _ hBpos.le
      dsimp only [n,D,V,m]
      exact_mod_cast card_four_proper_axes_le b U
    _ = (((m+2).descFactorial 2:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark (m+2))*
        ((m.descFactorial 2:ℝ)*D)*totalRatio m := by
      rw [hd,hV,show m+2=n by rfl]
      field_simp [hBpos.ne',hMpos.ne']
    _ ≤ ((4*(2:ℝ)^(1/2:ℝ))*(2*(((n+1:ℕ):ℝ)))^4*(2:ℝ)^(-((m:ℕ):ℝ)/4))*
        ((((n+1:ℕ):ℝ)^2)*D)*totalRatio m := by
      apply mul_le_mul_of_nonneg_right _ hVpos
      exact mul_le_mul hpoint (mul_le_mul_of_nonneg_right hmark (by dsimp [D]; positivity))
        (by dsimp [D]; positivity) (by positivity)
    _ = _ := by dsimp only [n,m,D]; ring

private theorem cyclic_four_proper_axis_local_even_polynomial (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] [IsCyclic U] : EvenFamilyPolynomialForwardBound
    (fun _ H => ∃ u, InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥) := by
  let D : ℝ := Nat.card {N : Subgroup U // N ≠ ⊥}
  let K := 64*(2:ℝ)^(1/2:ℝ)*D
  intro k
  refine ⟨K*(2:ℝ)^(6+k:ℕ),by dsimp [K,D]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),
    eventually_shifted_pow_le_mul_two_rpow 1 (6+k) (show (0:ℝ) < 1/8 by norm_num)]
    with n hn hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^(6+k)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(6+k)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  obtain ⟨b,rfl⟩ : ∃ b, n = b+4 := ⟨n-4,by omega⟩
  let m := b+2
  have hm : (b+4:ℝ) ≤ 2*m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hdecay : (2:ℝ)^(-((m:ℕ):ℝ)/4) ≤ (2:ℝ)^(-(1/8:ℝ)*(b+4:ℕ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hrest : (2:ℝ)^(-((1/8:ℝ)/2)*(b+4:ℕ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hprice : ((b+5:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*(b+4:ℕ)) ≤
      (2:ℝ)^(6+k:ℕ)/((b+5:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_right_comm,← pow_add]
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hrest)
  have hsum : totalRatio m ≤ evenForwardSum (b+4) :=
    (Finset.single_le_sum (f := totalRatio) (fun t _ => familyRatio_nonneg t _)
      (Finset.mem_range.mpr (show m < b+4+1 by dsimp [m]; omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have h := cyclic_four_proper_axis_ratio_le b U
  apply h.trans
  have hf : ((b+5:ℕ):ℝ)^6*(2:ℝ)^(-((m:ℕ):ℝ)/4) ≤
      (2:ℝ)^(6+k:ℕ)/((b+5:ℕ):ℝ)^k :=
    (mul_le_mul_of_nonneg_left hdecay (by positivity)).trans hprice
  rw [mul_assoc K, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by dsimp [K,D]; positivity))
    hsum (familyRatio_nonneg _ _) (by dsimp [K,D]; positivity)

/-- Proper actual axes in transitive cyclic four-point actions have
inverse-polynomial even forward bounds with arbitrary exterior. -/
theorem cyclic_four_proper_axis_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicFourProperAxis H) := by
  let T := {U : Subgroup (Perm (Fin 4)) // IsPretransitive U (Fin 4) ∧ IsCyclic U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u t.val ∧ localKernel H u t.val ≠ ⊥
  have hr := even_family_polynomial_exists_finite P (fun t => by
    let := t.property.1
    let := t.property.2
    exact cyclic_four_proper_axis_local_even_polynomial t.val)
  apply hr.mono
  rintro _ _ _ ⟨U,hU,u,hu,hN⟩
  exact ⟨⟨U,hU⟩,u,hu,hN⟩

/-- On a full cyclic-four axis the actual exterior surjects onto the
cyclic group of order four. -/
theorem cyclic_four_full_axis_exterior_epimorphism {b : ℕ}
    {H : Subgroup (Perm (Fin (b+4)))} {U : Subgroup (Perm (Fin 4))}
    [IsPretransitive U (Fin 4)] [IsCyclic U]
    {u : Fin 4 ↪ Fin (b+4)} (hu : InducesLocalAction H u U)
    (h0 : localKernel H u U = ⊥) :
    ∃ f : inducedExterior u U ⟨H,hu⟩ →* MulZMod4, Function.Surjective f := by
  let : CommGroup U := IsCyclic.commGroup
  let E := inducedLocalActionEquiv u U
  let x := E.symm ⟨H,hu⟩
  let A := orbitQuotientMapEquivFibre (L := U) x.1
  let y := A.symm x.2
  have hy : y.1.val = ⊥ := by
    have hN := orbitQuotientMapEquivFibre_goursatSnd y
    change (A (A.symm x.2)).val.goursatSnd = y.1.val at hN
    rw [Equiv.apply_symm_apply] at hN
    have hx := inducedLocalActionEquiv_localKernel u U x
    change localKernel (E (E.symm ⟨H,hu⟩)).val u U = x.2.val.goursatSnd at hx
    rw [Equiv.apply_symm_apply,h0] at hx
    exact hN.symm.trans hx.symm
  let : y.1.val.Normal := y.1.property
  let e := (QuotientGroup.quotientMulEquivOfEq hy).trans (QuotientGroup.quotientBot (G := U))
  let c : U ≃* MulZMod4 := mulEquivOfCyclicCardEq
    ((BinaryNormalF.degreeFour_card_eq_four_of_commutative U).trans natCard_mulZMod4.symm)
  exact ⟨(c.toMonoidHom.comp e.toMonoidHom).comp y.2.val,
    c.surjective.comp (e.surjective.comp y.2.property)⟩

/-- Removing the proper quotient axes and the large packets leaves a full
four-point axis with positive support multiplicity below the cutoff. -/
theorem cyclic_four_full_axis_small_residual {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasCyclicTransitiveOrbit 4 H) (hproper : ¬ HasCyclicFourProperAxis H)
    (hlarge : ¬ HasLargeCyclicFourPacket H) :
    HasCyclicFourFullAxis H ∧ 0 < Nat.card (regularCyclicFourSupports H) ∧
      Nat.card (regularCyclicFourSupports H) < 64*(Nat.log 2 n+1) :=
  ⟨((hasCyclicTransitiveOrbit_four_iff_axes H).mp h).resolve_left hproper,
    regularCyclicFourSupports_count_residual h hlarge⟩

/-- info: 'Erdos1162.cyclic_four_proper_axis_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cyclic_four_proper_axis_even_polynomial

end Erdos1162
