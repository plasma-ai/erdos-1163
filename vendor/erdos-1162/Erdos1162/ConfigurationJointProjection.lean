module

public import Erdos1162.BinaryProjections
public import Erdos1162.ConfigurationCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint block projections of labelled configurations

`ConfigurationJointFull w x` requires full joint projection onto every set of at most `w` orbit
blocks. `configurationJointFull_failure_le` bounds the fraction of rank-`R` labelled configurations
failing this condition by `5 · 2^(4w) (w + 1)(R + 1)^w (1/2)^⌊R/4⌋`. At rank `⌊n/2⌋`,
`configurationJointFull_failure_le_degree` bounds the fraction by
`10 · 2^(4w) (w + 1)(n + 1)^w 2^(-n/8)`.
-/

@[expose] public section

namespace Erdos1162

variable {R : ℕ} {ε : Bool}

/-- Read the binary quotient coordinates on a selected set of orbit blocks. -/
noncomputable def configurationSelectedProjection (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    (Fin R → ZMod 2) →ₗ[ZMod 2] ((i : ↥t) → Fin (profileOrbitRank i.val.1) → ZMod 2) :=
  LinearMap.pi (fun i : ↥t => configurationProjection p i.val)

theorem configurationSelectedProjection_surjective (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    Function.Surjective (configurationSelectedProjection p t) := by
  classical
  intro y
  let f (i : ProfileBlock ε p.val) : Fin (profileOrbitRank i.1) → ZMod 2 :=
    if hi : i ∈ t then y ⟨i,hi⟩ else 0
  refine ⟨(configurationCoordinates p).symm f,?_⟩
  funext i
  simp [configurationSelectedProjection,configurationProjection,f,i.property]

/-- A configuration projects fully onto every selection of at most w blocks. -/
def ConfigurationJointFull (w : ℕ) (x : LabelledConfiguration R ε) : Prop :=
  ∀ (t : Finset (ProfileBlock ε x.1.val)), t.card ≤ w →
    x.2.2.map (configurationSelectedProjection x.1 t) = ⊤

private abbrev SelectedCoordinates (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) := Σ i : ↥t, Fin (profileOrbitRank i.val.1)

private theorem card_selectedCoordinates_le (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    Fintype.card (SelectedCoordinates p t) ≤ 4*t.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : ↥t, 4 := Finset.sum_le_sum fun i _ => profileOrbitRank_le_four i.val.1
    _ = _ := by simp [Nat.mul_comm]

private noncomputable def flattenSelectedCoordinates (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    ((i : ↥t) → Fin (profileOrbitRank i.val.1) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (Fintype.card (SelectedCoordinates p t)) → ZMod 2) :=
  (LinearEquiv.piCurry (ZMod 2)
    (fun (i : ↥t) (_ : Fin (profileOrbitRank i.val.1)) => ZMod 2)).symm.trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (Fintype.equivFin (SelectedCoordinates p t)).symm)

open scoped Classical in
private theorem bounded_finset_count_le {B : Type*} [Finite B]
    (w N : ℕ) (hN : Nat.card B ≤ N) (hN₁ : 1 ≤ N) :
    Nat.card {t : Finset B // t.card ≤ w} ≤ (w+1)*N^w := by
  let : Fintype B := Fintype.ofFinite B
  let A := {t : Finset B // t.card ≤ w}
  let T := Σ k : Fin (w+1), {t : Finset B // t.card = k.val}
  let f (t : A) : T :=
    ⟨⟨t.val.card,Nat.lt_succ_of_le t.property⟩,t.val,rfl⟩
  have hf : Function.Injective f := by
    intro t u h
    exact Subtype.ext (congrArg (fun j : T => j.2.val) h)
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (w+1), N^w := by
      apply Finset.sum_le_sum
      intro k _
      rw [Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_eq_nat_card]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left hN _).trans
          (Nat.pow_le_pow_right hN₁ (Nat.le_of_lt_succ k.isLt)))
    _ = _ := by simp

private instance (d : ℕ) : Finite (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private theorem cardinal_projectionWitness_le {ι : Type*} [Finite ι] (d : ι → ℕ)
    (m : ℕ) (hd : ∀ i, d i ≤ m) : Nat.card (ProjectionWitness d) ≤ 2^m*Nat.card ι := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  unfold ProjectionWitness
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : ι, 2^m := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ Nat.card (Module.Dual (ZMod 2) (Fin (d i) → ZMod 2)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = 2^d i := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Subspace.dual_finrank_eq]
          simp
        _ ≤ 2^m := Nat.pow_le_pow_right (by decide) (hd i)
    _ = _ := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]

private theorem projectionFailure_withBound_le (R m : ℕ) {ι : Type*} [Finite ι]
    {d : ι → ℕ} (hd : ∀ i, d i ≤ m)
    (p : ∀ i, (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hp : ∀ i, Function.Surjective (p i)) :
    uniformFraction (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => ∃ i, S.map (p i) ≠ ⊤) ≤
      5*(2:ℝ)^m*Nat.card ι*(1/2:ℝ)^(R/4) := by
  classical
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let : Fintype (ProjectionWitness d) := Fintype.ofFinite _
  let B (w : ProjectionWitness d) := {S : U | S ≤ LinearMap.ker (projectionFunctional p w)}
  have he : {S : U | ∃ i, S.map (p i) ≠ ⊤} = ⋃ w, B w := by
    ext S
    simpa [B] using projection_failure_iff p S
  change (({S : U | ∃ i, S.map (p i) ≠ ⊤}).ncard:ℝ)/Nat.card U ≤ _
  rw [he]
  have hu : (((⋃ w, B w).ncard:ℕ):ℝ) ≤ ∑ w, ((B w).ncard:ℝ) := by
    exact_mod_cast Set.ncard_iUnion_le_of_fintype B
  calc
    _ ≤ (∑ w, ((B w).ncard:ℝ))/Nat.card U :=
      div_le_div_of_nonneg_right hu (by positivity)
    _ = ∑ w, (B w).ncard/(Nat.card U:ℝ) := Finset.sum_div ..
    _ ≤ ∑ _ : ProjectionWitness d, 5*(1/2:ℝ)^(R/4) := by
      apply Finset.sum_le_sum
      intro w _
      exact uniformFraction_kernel_le R (projectionFunctional p w) (projectionFunctional_ne_zero p hp w)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
      have hc : (Nat.card (ProjectionWitness d):ℝ) ≤ (2:ℝ)^m*Nat.card ι := by
        exact_mod_cast cardinal_projectionWitness_le d m hd
      calc
        _ ≤ ((2:ℝ)^m*Nat.card ι)*(5*(1/2:ℝ)^(R/4)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 850000 in
/-- Uniformly in the profile and the labelling, the cost of testing all
selections of at most w blocks is polynomial in the binary rank. -/
theorem configurationJointFull_failure_le (R w : ℕ) (ε : Bool) :
    uniformFraction (fun x : LabelledConfiguration R ε => ¬ ConfigurationJointFull w x) ≤
      5*(2:ℝ)^(4*w)*(w+1)*((R:ℝ)+1)^w*(1/2:ℝ)^(R/4) := by
  classical
  change uniformFraction (fun x : LabelledConfiguration R ε =>
    ¬ ∀ (t : Finset (ProfileBlock ε x.1.val)), t.card ≤ w →
      x.2.2.map (configurationSelectedProjection x.1 t) = ⊤) ≤ _
  refine labelledConfiguration_probability_le ε R (fun p _ S =>
    ¬ ∀ (t : Finset (ProfileBlock ε p.val)), t.card ≤ w →
      S.map (configurationSelectedProjection p t) = ⊤) ?_
  intro p l
  let T := {t : Finset (ProfileBlock ε p.val) // t.card ≤ w}
  let d (t : T) := Fintype.card (SelectedCoordinates p t.val)
  let q (t : T) := (flattenSelectedCoordinates p t.val).toLinearMap.comp
    (configurationSelectedProjection p t.val)
  have hq (t : T) : Function.Surjective (q t) :=
    (flattenSelectedCoordinates p t.val).surjective.comp
      (configurationSelectedProjection_surjective p t.val)
  have hd (t : T) : d t ≤ 4*w :=
    (card_selectedCoordinates_le p t.val).trans (Nat.mul_le_mul_left 4 t.property)
  have htop (S : Submodule (ZMod 2) (Fin R → ZMod 2)) (t : T) :
      S.map (q t) = ⊤ ↔ S.map (configurationSelectedProjection p t.val) = ⊤ := by
    rw [show q t = (flattenSelectedCoordinates p t.val).toLinearMap.comp
      (configurationSelectedProjection p t.val) from rfl,Submodule.map_comp]
    simp
  have hfailure : (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) =>
      ¬ ∀ (t : Finset (ProfileBlock ε p.val)), t.card ≤ w →
        S.map (configurationSelectedProjection p t) = ⊤) =
      (fun S => ∃ t : T, S.map (q t) ≠ ⊤) := by
    funext S
    apply propext
    simp only [not_forall]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨⟨t,ht⟩,fun h => hp ((htop S ⟨t,ht⟩).mp h)⟩
    · rintro ⟨t,hp⟩
      exact ⟨t.val,t.property,fun h => hp ((htop S t).mpr h)⟩
  rw [hfailure]
  apply (projectionFailure_withBound_le R (4*w) hd q hq).trans
  have hT : (Nat.card T:ℝ) ≤ (w+1)*((R:ℝ)+1)^w := by
    exact_mod_cast bounded_finset_count_le w (R+1) (card_profileBlock_le p) (by omega)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 5*(2:ℝ)^(4*w)))
    (by positivity : 0 ≤ (1/2:ℝ)^(R/4))).trans_eq (by ring)

/-- A polynomial number of tested block sets preserves exponential decay
in the permutation degree. -/
theorem configurationJointFull_failure_le_degree (n w : ℕ) (ε : Bool) :
    uniformFraction (fun x : LabelledConfiguration (n/2) ε => ¬ ConfigurationJointFull w x) ≤
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  apply (configurationJointFull_failure_le (n/2) w ε).trans
  have hn : ((n/2:ℕ):ℝ)+1 ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n 2) 1
  have hpow : (((n/2:ℕ):ℝ)+1)^w ≤ ((n:ℝ)+1)^w := pow_le_pow_left₀ (by positivity) hn _
  have hf : (1/2:ℝ)^((n/2)/4) ≤ 2*(2:ℝ)^(-(n:ℝ)/8) := by
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have hfloor : (n:ℝ) ≤ 8*((n/2/4:ℕ):ℝ)+7 := by
      exact_mod_cast (show n ≤ 8*(n/2/4)+7 by omega)
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -((n/2/4:ℕ):ℝ) ≤ 1-(n:ℝ)/8 by linarith)).trans_eq
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,neg_div]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hf
    (by positivity) (by positivity)).trans_eq (by ring)

end Erdos1162

/-- info: 'Erdos1162.configurationJointFull_failure_le_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.configurationJointFull_failure_le_degree
