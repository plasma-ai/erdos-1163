module

public import Erdos1162.QuotientMapComparison
public import Erdos1162.OrbitQuotientCover
public import Erdos1162.EvenRemainderAssembly
import all Erdos1162.EvenPrimitivePredecessor
import all Erdos1162.MarkedComparator
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.SmallKernelEightComparator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even forward bound for central binary axes on eight points

`card_inducesLocalAction_exact_axis_le` counts subgroups with fixed local kernel `N` by epimorphisms
to `U ⧸ N`, and `card_exact_axis_le_comparator` compares this count with a fixed action. For
`U ≤ S_8`, if `U ⧸ N` surjects onto a subgroup of `S_4` with kernel of order at most two,
`central_binary_exact_axis_even_polynomial` gives every even inverse-polynomial forward bound for
the exact axis. `central_binary_axis_eight_even_polynomial` gives the bound for the union of these
eight-point cases.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local instance finiteExactAxisHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- On fixed labels, count only the epimorphisms to the specified
normal quotient of the original local group. -/
theorem card_inducesLocalAction_exact_axis_le {b w : ℕ}
    (u : Fin w ↪ Fin (b+w)) (U : Subgroup (Perm (Fin w)))
    (N : Subgroup U) [N.Normal] :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      InducesLocalAction H u U ∧ localKernel H u U = N} ≤
        ∑ J : Subgroup (Perm (Fin b)),
          Nat.card {f : J →* U ⧸ N // Function.Surjective f} := by
  classical
  let E := (Equiv.sigmaCongrRight (fun J : Subgroup (Perm (Fin b)) =>
    orbitQuotientMapEquivFibre (L := U) J)).trans (inducedLocalActionEquiv u U)
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ localKernel H u U = N}
  let Dst := Σ J : Subgroup (Perm (Fin b)), {f : J →* U ⧸ N // Function.Surjective f}
  let code (x : Dst) := E ⟨x.1,⟨N,inferInstance⟩,x.2⟩
  have haxis (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      localKernel (E y).val u U = y.2.1.val :=
    (inducedLocalActionEquiv_localKernel u U _).trans (orbitQuotientMapEquivFibre_goursatSnd y.2)
  have hsurv (x : Src) : ∃ y : Dst, code y = ⟨x.val,x.property.1⟩ := by
    let h : {H // InducesLocalAction H u U} := ⟨x.val,x.property.1⟩
    rcases hdec : E.symm h with ⟨J,⟨M,hM⟩,f⟩
    have he : E ⟨J,⟨M,hM⟩,f⟩ = h := by
      rw [← hdec]
      exact E.apply_symm_apply _
    have hn : localKernel h.val u U = N := x.property.2
    rw [← he,haxis] at hn
    change M = N at hn
    subst M
    exact ⟨⟨J,f⟩,he⟩
  let enc (x : Src) : Dst := (hsurv x).choose
  have hi : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (congrArg (fun H : {H // InducesLocalAction H u U} => H.val)
      ((hsurv x).choose_spec.symm.trans ((congrArg code h).trans (hsurv y).choose_spec)))
  simpa only [Dst,Nat.card_sigma] using Nat.card_le_card_of_injective enc hi

/-- Allow arbitrary placements of an exact axis and use a fixed
comparison action to sum the epimorphisms over all exterior groups. -/
theorem card_exact_axis_le_comparator {b w v D : ℕ}
    (U : Subgroup (Perm (Fin w))) (N : Subgroup U) [N.Normal]
    (L : Subgroup (Perm (Fin v)))
    (hcomp : ∀ J : Subgroup (Perm (Fin b)),
      Nat.card {f : J →* U ⧸ N // Function.Surjective f} ≤ D * Nat.card (OrbitQuotientMap J L)) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N} ≤
        (b+w).descFactorial w * (D * Nat.card (Subgroup (Perm (Fin (b+v))))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N}
  let Rows (u : Fin w ↪ Fin (b+w)) := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ localKernel H u U = N}
  let mark (x : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨x.property.choose,x.val,x.property.choose_spec⟩
  apply (Nat.card_le_card_of_injective mark (fun _ _ h => Subtype.ext
    (congrArg (fun y : Σ u : Fin w ↪ Fin (b+w), Rows u => y.2.val) h))).trans
  rw [Nat.card_sigma]
  have htotal : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let u : Fin v ↪ Fin (b+v) := Fin.castLEEmb (Nat.le_add_left _ _)
    rw [← card_inducesLocalAction u L]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), D * Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      apply Finset.sum_le_sum
      intro u _
      apply (card_inducesLocalAction_exact_axis_le u U N).trans
      apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left D htotal
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin]
      rfl

/-- A marked family bounded by one fewer label times a fixed pointing
cost gives every inverse-polynomial forward bound in even degree. -/
theorem even_family_polynomial_of_pointed_predecessor {w D : ℕ} (hw : 0 < w)
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hcount : ∀ b : ℕ, Nat.card {H : Subgroup (Perm (Fin (b+w))) // P (b+w) H} ≤
      (b+w).descFactorial w * (D * Nat.card (Subgroup (Perm (Fin (b+(w-1))))))) :
    EvenFamilyPolynomialForwardBound P := by
  have hrow : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (P n) ≤
      (64*(D:ℝ)) * ((n+1:ℕ):ℝ)^(w+3) *
        (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) *
          subgroupFamilyRatio (n-1) (fun _ => True) := by
    filter_upwards [eventually_ge_atTop w] with n hn
    let b := n-w
    let m := n-1
    have hbn : b+w = n := by dsimp [b]; omega
    have hbm : b+(w-1) = m := by dsimp [b,m]; omega
    have hmn : m+1 = n := by dsimp [m]; omega
    have he : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by
      exact_mod_cast (show m+2 = n+1 by omega)
    have hbench := benchmark_predecessor_div_le_parity m
    rw [hmn,he] at hbench
    have hncount := hcount b
    rw [hbn,hbm] at hncount
    have hc : (Nat.card {H : Subgroup (Perm (Fin n)) // P n H}:ℝ) ≤
        ((n+1:ℕ):ℝ)^w * ((D:ℝ) * Nat.card (Subgroup (Perm (Fin m)))) := by
      exact_mod_cast hncount.trans (Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow n w).trans
        (Nat.pow_le_pow_left (by omega : n ≤ n+1) w)))
    calc
      _ ≤ (((n+1:ℕ):ℝ)^w * ((D:ℝ) * Nat.card (Subgroup (Perm (Fin m))))) /
          subgroupCountBenchmark n := div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos _).le
      _ = ((D:ℝ) * ((n+1:ℕ):ℝ)^w) * (subgroupCountBenchmark m / subgroupCountBenchmark n) *
          subgroupFamilyRatio m (fun _ => True) := by
        rw [subgroupFamilyRatio,Nat.card_subtype_true]
        field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos n).ne']
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbench (by positivity :
          0 ≤ (D:ℝ) * ((n+1:ℕ):ℝ)^w)) (familyRatio_nonneg m (fun _ => True))
        simpa only [m,pow_add,mul_assoc,mul_left_comm,mul_comm] using h
  obtain ⟨K,hK,hpoly⟩ := even_ambient_row_of_predecessor
    (fun n => subgroupFamilyRatio n (fun _ => True)) (fun n => subgroupFamilyRatio n (P n))
    (fun n => familyRatio_nonneg n _) (w+3) (64*(D:ℝ)) (by positivity) hrow
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (c := 1/16) (by norm_num) hpoly

/-- The quotient linking the orbit to the exterior has a central binary
kernel over a group acting faithfully on four labels. -/
def HasFourLabelCentralQuotient (Q : Type) [Group Q] : Prop :=
  ∃ (A : Subgroup (Perm (Fin 4))) (p : Q →* A), Function.Surjective p ∧ Nat.card p.ker ≤ 2

/-- The binary kernel is encoded on two additional labels, giving a
six-label comparator for a specified actual eight-point quotient. -/
theorem central_binary_exact_axis_even_polynomial
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (h : HasFourLabelCentralQuotient (U ⧸ N)) :
    EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  obtain ⟨A,p,hp,hK⟩ := h
  let C := Multiplicative (ZMod 2)
  let j : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)
  let f : A × C →* Perm (Fin 7) := (Perm.viaEmbeddingHom j).comp (productTopAction A)
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective j).comp
    (productTopAction_injective A)
  let L := f.range
  let e : L ≃* A × C := (MonoidHom.ofInjective hf).symm
  let D := Nat.card {M : Subgroup (U ⧸ N) // M.Normal} * (1+2^Nat.card A)
  apply even_family_polynomial_of_pointed_predecessor (D := D) (by decide : 0 < 8)
  intro b
  apply card_exact_axis_le_comparator (b := b) U N L
  intro J
  have hq := card_surjective_le_card_orbitQuotientMap
    (π := MonoidHom.id (U ⧸ N)) Function.surjective_id J
  have hcentral : p.ker ≤ Subgroup.center (U ⧸ N) := fun z hz =>
    Subgroup.mem_center_iff.mpr fun x => (small_normal_subgroup_central p.ker hK z hz x).symm
  have hc := card_orbitQuotientMap_le_of_ker_le_center hp hcentral hK J
  exact hq.trans (hc.trans (Nat.mul_le_mul_left D
    (orbitQuotientMap_card_le_of_surjective J e.toMonoidHom e.surjective)))

/-- An actual eight-point orbit has a quotient with a four-label central
comparison. The exact original kernel is retained in the predicate. -/
def HasCentralBinaryAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n), InducesLocalAction H u U ∧
    ∃ N : {N : Subgroup U // N.Normal}, localKernel H u U = N.val ∧
      (letI := N.property; HasFourLabelCentralQuotient (U ⧸ N.val))

/-- Unpoint and sum over the finite collection of original local groups
and their actual central comparison axes. -/
theorem central_binary_axis_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCentralBinaryAxisEight H) := by
  let T := Σ U : Subgroup (Perm (Fin 8)),
    {N : {N : Subgroup U // N.Normal} // letI := N.property; HasFourLabelCentralQuotient (U ⧸ N.val)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
    ∃ u, InducesLocalAction H u t.1 ∧ localKernel H u t.1 = t.2.val.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    let := t.2.val.property
    exact central_binary_exact_axis_even_polynomial t.1 t.2.val.val t.2.property
  apply (even_family_polynomial_exists_finite P hrow).mono
  rintro n _ H ⟨U,u,hu,N,hN,hc⟩
  exact ⟨⟨U,⟨N,hc⟩⟩,u,hu,hN⟩

/-- info: 'Erdos1162.central_binary_axis_eight_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms central_binary_axis_eight_even_polynomial

end Erdos1162
