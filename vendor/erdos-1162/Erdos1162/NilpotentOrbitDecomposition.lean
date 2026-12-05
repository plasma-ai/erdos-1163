module

public import Erdos1162.CompressedOrbitLabels
public import Erdos1162.CoprimeOrbitSigmaGrid
public import Erdos1162.NilpotentLabelCutoff
public import Erdos1162.NilpotentOrbitFamilies
public import Erdos1162.NilpotentPrimeParts
public import Erdos1162.NilpotentCountConvolution

/-!
# Splitting bounded nilpotent groups into binary and odd factors

`exists_nilpotent_factor_label_chart` shows that a nilpotent `K ≤ S_b` with orbit cutoff `T` has a
factor label chart whose compressed images lie in `BoundedBinaryFamily T a` and
`BoundedOddNilpotentFamily T d` with `a + d ≤ b`. Hence `bounded_nilpotent_count_le_factor_labels`
bounds `BoundedNilpotentFamily T b` by `(b+1)^(3b)` times the convolution of the two factor counts,
and `bounded_nilpotent_card_of_binary_and_odd` turns factor bounds `2^(b²/16 + O(b log b))` into a
bound of the same form for nilpotent groups.
-/

public section

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

open CoprimeTransitiveFactors ActiveOrbitCoordinates

/-- The actual compressed images inherit the cutoff and use at most
the original number of labels in total. -/
theorem exists_nilpotent_factor_label_chart {T b : ℕ} (K : Subgroup (Perm (Fin b)))
    [Group.IsNilpotent K] (hK : HasOrbitCutoff T K) :
    ∃ (a d : ℕ) (h : a+d ≤ b) (B : BoundedBinaryFamily T a) (O : BoundedOddNilpotentFamily T d),
      Nonempty (FactorLabelChart K B.val O.val h) := by
  classical
  let P := primePart K 2
  let Q := primeComplPart K 2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let split : K ≃* P × Q := (primePartProdEquiv K 2).symm
  let : MulAction (P × Q) (Fin b) := MulAction.compHom (Fin b) split.symm.toMonoidHom
  let I := OrbitGridIndex P Q (Fin b)
  let : Fintype I := Fintype.ofFinite _
  let L (i : I) := OrbitGridLeft i
  let R (i : I) := OrbitGridRight i
  let (i : I) : Nonempty (L i) := ⟨QuotientGroup.mk (1:P)⟩
  let (i : I) : Nonempty (R i) := ⟨QuotientGroup.mk (1:Q)⟩
  have hcop : Nat.Coprime (Nat.card P) (Nat.card Q) :=
    coprime_card_primePart_card_primeComplPart K 2
  let grid : Fin b ≃ Σ i, L i × R i := orbitSigmaGrid hcop
  have hgrid (g : K) (x : Fin b) :
      grid (g.val x) =
        ⟨(grid x).1,((split g).1 • (grid x).2.1,(split g).2 • (grid x).2.2)⟩ := by
    have hsmul : (split g) • x = g.val x := by
      change (split.symm (split g)).val x = _
      rw [MulEquiv.symm_apply_apply]
    simpa only [hsmul] using orbitSigmaGrid_equivariant hcop (split g) x
  have hI : Nat.card I ≤ b := by
    let π : Fin b → I := fun x => (grid x).1
    have hπ : Function.Surjective π := by
      intro i
      let v : Σ j, L j × R j := ⟨i,⟨Classical.choice inferInstance,Classical.choice inferInstance⟩⟩
      exact ⟨grid.symm v,by simp only [π,Equiv.apply_symm_apply,v]⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective π hπ
  have hsum : (∑ i, Nat.card (L i)*Nat.card (R i)) = b := by
    have h := Nat.card_congr grid.symm
    simpa only [Nat.card_sigma,Nat.card_prod,Nat.card_fin] using h
  let a := Nat.card (ActiveOrbitCoordinates L)
  let d := Nat.card (ActiveOrbitCoordinates R)
  have h : a+d ≤ b := activeOrbitCoordinates_degree_add_le L R hsum
  have ha : a ≤ b := by omega
  have hd : d ≤ b := by omega
  let p := permHom L P
  let q := permHom R Q
  let C := factorLabelChartOfOrbitGrid L R split grid hI h hgrid
  have hBL (k : Fin a) : ∃ x, (C.labels x).2.1 = factorLabelEmbedding ha k := by
    obtain ⟨i,u,hu⟩ := label_covers L ha k
    let v : Σ j, L j × R j := ⟨i,⟨u,Classical.choice inferInstance⟩⟩
    refine ⟨grid.symm v,?_⟩
    change label L ha (grid (grid.symm v)).1 (grid (grid.symm v)).2.1 = _
    rw [grid.apply_symm_apply v]
    exact hu
  have hOR (k : Fin d) : ∃ x, (C.labels x).2.2 = factorLabelEmbedding hd k := by
    obtain ⟨i,u,hu⟩ := label_covers R hd k
    let v : Σ j, L j × R j := ⟨i,⟨Classical.choice inferInstance,u⟩⟩
    refine ⟨grid.symm v,?_⟩
    change label R hd (grid (grid.symm v)).1 (grid (grid.symm v)).2.2 = _
    rw [grid.apply_symm_apply v]
    exact hu
  obtain ⟨hCutB,hCutO⟩ := C.cutoff_factors hK hBL hOR
  have hBinary : IsPGroup 2 p.range :=
    (isPGroup_primePart K 2).of_surjective p.rangeRestrict p.rangeRestrict_surjective
  have hOdd : ¬ 2 ∣ Nat.card q.range := Nat.prime_two.coprime_iff_not_dvd.mp
    ((coprime_card_primeComplPart K 2).of_dvd_left (Subgroup.card_range_dvd q)).symm
  have hNil : Group.IsNilpotent q.range :=
    Group.nilpotent_of_surjective q.rangeRestrict q.rangeRestrict_surjective
  exact ⟨a,d,h,⟨p.range,hBinary,hCutB⟩,⟨q.range,hNil,hOdd,hCutO⟩,⟨C⟩⟩

/-- The labelled nilpotent family is bounded by the physical binary and odd
convolution with the exact three labels per original point. -/
theorem bounded_nilpotent_count_le_factor_labels (T b : ℕ) :
    Nat.card (BoundedNilpotentFamily T b) ≤ (b+1)^(3*b) *
      ∑ z ∈ (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun z => z.1+z.2 ≤ b),
        Nat.card (BoundedBinaryFamily T z.1)*Nat.card (BoundedOddNilpotentFamily T z.2) := by
  apply subgroup_count_le_factor_labels b (fun K => Group.IsNilpotent K ∧ HasOrbitCutoff T K)
    (fun _ K => IsPGroup 2 K ∧ HasOrbitCutoff T K)
    (fun _ K => Group.IsNilpotent K ∧ ¬ 2 ∣ Nat.card K ∧ HasOrbitCutoff T K)
  intro K hK
  let : Group.IsNilpotent K := hK.1
  obtain ⟨a,d,h,B,O,hchart⟩ := exists_nilpotent_factor_label_chart K hK.2
  exact ⟨a,d,h,B.val,O.val,B.property,O.property,hchart⟩

/-- Upper counts of the two compressed factor families imply the desired
bounded nilpotent estimate with the same quadratic coefficient. -/
theorem bounded_nilpotent_card_of_binary_and_odd {T : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hBinary : ∀ b, (Nat.card (BoundedBinaryFamily T b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+A*b*Real.logb 2 (b+2)))
    (hOdd : ∀ b, (Nat.card (BoundedOddNilpotentFamily T b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+B*b*Real.logb 2 (b+2))) :
    ∀ b, (Nat.card (BoundedNilpotentFamily T b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+(A+B+5)*b*Real.logb 2 (b+2)) :=
  bounded_nilpotent_count_of_factor_counts hA hB hBinary hOdd
    (bounded_nilpotent_count_le_factor_labels T)

/-- info: 'Erdos1162.bounded_nilpotent_card_of_binary_and_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_nilpotent_card_of_binary_and_odd

end Erdos1162
