module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring

/-!
# Moment layers on sixteen regular labels

For binary functions on `BitVec 4`, write `Δ_a` for translation difference and `S,T` for the layers
where moments of degree below two and three vanish. The augmentation of `S` lies in `T`, and `v ∈ S`
if its differences along two distinct nonzero directions lie in `T`
(`mem_second_of_two_deltas_mem_third`). For independent `a,b,c`, if `Δ_a u`, `Δ_b v`, `Δ_c w` lie in
`S` and both `Δ_b u + Δ_a v` and `Δ_c u + Δ_a w` lie in `T`, then `Δ_a u ∈ T`
(`square_mem_third_of_mixed`).
-/

@[expose] public section

namespace Erdos1162.ElementarySixteenMoment

open scoped BigOperators

set_option autoImplicit false

local instance : Fintype (BitVec 4) :=
  Fintype.ofEquiv (Fin (2 ^ 4)) BitVec.equivFin.toEquiv.symm

abbrev Vector := BitVec 4 → ZMod 2

/-- A regular sixteen-point label, regarded as four binary coordinates. -/
def coord (a : BitVec 4) (i : Fin 4) : ZMod 2 := (a.getLsbD i.val).toNat

/-- The translation difference of a function on the regular sixteen labels. -/
def delta (a : BitVec 4) (v : Vector) : Vector := fun x => v (a ^^^ x) + v x

def total (v : Vector) : ZMod 2 := ∑ x : BitVec 4, v x

def linear (v : Vector) (i : Fin 4) : ZMod 2 :=
  ∑ x : BitVec 4, coord x i * v x

def quadratic (v : Vector) (i j : Fin 4) : ZMod 2 :=
  ∑ x : BitVec 4, coord x i * coord x j * v x

theorem total_eq_fin (v : Vector) : total v = ∑ x : Fin 16, v (BitVec.ofFin x) :=
  (Equiv.sum_comp BitVec.equivFin.toEquiv.symm v).symm

theorem linear_eq_fin (v : Vector) (i : Fin 4) :
    linear v i = ∑ x : Fin 16, coord (BitVec.ofFin x) i * v (BitVec.ofFin x) :=
  (Equiv.sum_comp BitVec.equivFin.toEquiv.symm (fun x => coord x i * v x)).symm

theorem quadratic_eq_fin (v : Vector) (i j : Fin 4) :
    quadratic v i j = ∑ x : Fin 16, coord (BitVec.ofFin x) i * coord (BitVec.ofFin x) j * v (BitVec.ofFin x) :=
  (Equiv.sum_comp BitVec.equivFin.toEquiv.symm (fun x => coord x i * coord x j * v x)).symm

/-- The linear functional given by a fixed weight on the labels. -/
def weighted (w : Vector) : Vector →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ x : BitVec 4, w x * v x
  map_add' v u := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- Covectors of degree at most one annihilate the second augmentation layer. -/
def second : Submodule (ZMod 2) Vector :=
  (weighted 1).ker ⊓ ⨅ i : Fin 4, (weighted fun x => coord x i).ker

/-- Covectors of degree at most two annihilate the third augmentation layer. -/
def third : Submodule (ZMod 2) Vector :=
  second ⊓ ⨅ i : Fin 4, ⨅ j : Fin 4, (weighted fun x => coord x i * coord x j).ker

/-- The span of all translation differences over the literal regular labels. -/
def augmentation (M : Submodule (ZMod 2) Vector) : Submodule (ZMod 2) Vector :=
  Submodule.span (ZMod 2) (Set.range fun p : BitVec 4 × M => delta p.1 p.2.val)

/-- Stability under all translations of the regular sixteen labels. -/
def Stable (M : Submodule (ZMod 2) Vector) : Prop :=
  ∀ a : BitVec 4, ∀ v ∈ M, (fun x => v (a ^^^ x)) ∈ M

theorem mem_second (v : Vector) : v ∈ second ↔ total v = 0 ∧ ∀ i, linear v i = 0 := by
  simp only [second, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    total, linear, weighted, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, one_mul]

theorem mem_third (v : Vector) : v ∈ third ↔ v ∈ second ∧ ∀ i j, quadratic v i j = 0 := by
  simp only [third, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    quadratic, weighted, LinearMap.coe_mk, AddHom.coe_mk]

private theorem add_self_eq_zero (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_mul]

theorem coord_xor (a x : BitVec 4) (i : Fin 4) :
    coord (a ^^^ x) i = coord a i + coord x i := by
  cases ha : a.getLsbD i.val <;> cases hx : x.getLsbD i.val <;>
    simp only [coord, BitVec.getLsbD_xor, ha, hx] <;> decide

private def xorEquiv (a : BitVec 4) : BitVec 4 ≃ BitVec 4 where
  toFun x := a ^^^ x
  invFun x := a ^^^ x
  left_inv x := by simp [← BitVec.xor_assoc]
  right_inv x := by simp [← BitVec.xor_assoc]

set_option maxHeartbeats 1200000 in
private theorem weighted_delta (a : BitVec 4) (v w : Vector) :
    (∑ x : BitVec 4, w x * delta a v x) =
      ∑ x : BitVec 4, (w (a ^^^ x) + w x) * v x := by
  have h := (Equiv.sum_comp (xorEquiv a) (fun x : BitVec 4 => w x * v (a ^^^ x))).symm
  change (∑ x, w x * v (a ^^^ x)) = ∑ x, w (a ^^^ x) * v (a ^^^ (a ^^^ x)) at h
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h
  rw [show (∑ x : BitVec 4, w x * delta a v x) =
      (∑ x : BitVec 4, w x * v (a ^^^ x)) + ∑ x : BitVec 4, w x * v x by
      simp only [delta, mul_add, Finset.sum_add_distrib], h]
  simp only [add_mul, Finset.sum_add_distrib]

@[simp]
theorem total_delta (a : BitVec 4) (v : Vector) : total (delta a v) = 0 := by
  rw [total]
  simp only [delta, Finset.sum_add_distrib]
  rw [show (∑ x : BitVec 4, v (a ^^^ x)) = ∑ x : BitVec 4, v x from
    Equiv.sum_comp (xorEquiv a) v]
  exact add_self_eq_zero _

theorem linear_delta (a : BitVec 4) (v : Vector) (i : Fin 4) :
    linear (delta a v) i = coord a i * total v := by
  rw [linear, weighted_delta, total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coord_xor, add_assoc, add_self_eq_zero, add_zero]

theorem quadratic_delta (a : BitVec 4) (v : Vector) (i j : Fin 4) :
    quadratic (delta a v) i j =
      coord a i * linear v j + coord a j * linear v i +
        coord a i * coord a j * total v := by
  rw [quadratic, weighted_delta]
  simp only [linear, total, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [coord_xor]
  have h := add_self_eq_zero (coord x i * coord x j)
  calc
    _ = (coord a i * (coord x j * v x) + coord a j * (coord x i * v x) +
      coord a i * coord a j * v x) + (coord x i * coord x j + coord x i * coord x j) * v x := by
        ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem quadratic_add (v w : Vector) (i j : Fin 4) :
    quadratic (v + w) i j = quadratic v i j + quadratic w i j := by
  simp [quadratic, mul_add, Finset.sum_add_distrib]

theorem delta_mem_third_of_mem_second {v : Vector} (hv : v ∈ second) (a : BitVec 4) :
    delta a v ∈ third := by
  obtain ⟨ht, hl⟩ := (mem_second v).mp hv
  apply (mem_third _).mpr
  refine ⟨(mem_second _).mpr ⟨total_delta _ _, fun i => ?_⟩, fun i j => ?_⟩
  · rw [linear_delta, ht, mul_zero]
  · simp [quadratic_delta, ht, hl]

/-- The translation differences of the second layer lie in the third layer. -/
theorem augmentation_second_le_third : augmentation second ≤ third := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,v⟩,rfl⟩
  exact delta_mem_third_of_mem_second v.property a

def coordCode (m : Fin 4 → ZMod 2) : BitVec 4 :=
  BitVec.ofBoolListLE [decide (m 0 = 1), decide (m 1 = 1), decide (m 2 = 1), decide (m 3 = 1)]

theorem coord_coordCode : ∀ (m : Fin 4 → ZMod 2) (i : Fin 4), coord (coordCode m) i = m i := by
  decide +kernel

private theorem coord_zero : ∀ i : Fin 4, coord 0 i = 0 := by decide +kernel

private theorem exists_nonzero_coord : ∀ a : BitVec 4,
    a ≠ 0 → ∃ i : Fin 4, coord a i ≠ 0 := by decide +kernel

private theorem total_eq_zero_of_delta_mem_second {a : BitVec 4} (ha : a ≠ 0) {v : Vector}
    (hv : delta a v ∈ second) : total v = 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coord a ha
  have h := ((mem_second (delta a v)).mp hv).2 i
  rw [linear_delta] at h
  have hOne : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide +kernel
  simpa only [hOne _ hi, one_mul] using h

private def wedge (a b : BitVec 4) (i j : Fin 4) : ZMod 2 :=
  coord a i * coord b j + coord a j * coord b i

private def det (a b c : BitVec 4) (i j k : Fin 4) : ZMod 2 :=
  coord a i * wedge b c j k + coord a j * wedge b c i k + coord a k * wedge b c i j

private theorem det_repeated (a m : BitVec 4) (i j k : Fin 4) : det a a m i j k = 0 := by
  unfold det wedge
  calc
    _ = (coord a i * coord a j * coord m k + coord a i * coord a j * coord m k) +
        (coord a i * coord a k * coord m j + coord a i * coord a k * coord m j) +
        (coord a j * coord a k * coord m i + coord a j * coord a k * coord m i) := by ring
    _ = _ := by simp only [add_self_eq_zero, add_zero]

private theorem det_of_wedge_pair (a b m n : BitVec 4)
    (h : ∀ i j, wedge b m i j + wedge a n i j = 0) (i j k : Fin 4) :
    det a b m i j k = 0 := by
  have hm (i j : Fin 4) : wedge b m i j = wedge a n i j := by
    rw [← add_zero (wedge b m i j), ← add_self_eq_zero (wedge a n i j), ← add_assoc, h, zero_add]
  simpa only [det, hm] using det_repeated a n i j k

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem mem_plane_of_det_zero : ∀ a b m : BitVec 4,
    a ≠ 0 → b ≠ 0 → a ≠ b →
    det a b m 0 1 2 = 0 → det a b m 0 1 3 = 0 →
    det a b m 0 2 3 = 0 → det a b m 1 2 3 = 0 →
    m = 0 ∨ m = a ∨ m = b ∨ m = a ^^^ b := by decide +kernel

set_option maxRecDepth 12000 in
private theorem mem_line_of_wedge_zero : ∀ a m : BitVec 4,
    a ≠ 0 →
    wedge a m 0 1 = 0 → wedge a m 0 2 = 0 → wedge a m 0 3 = 0 →
    wedge a m 1 2 = 0 → wedge a m 1 3 = 0 → wedge a m 2 3 = 0 →
    m = 0 ∨ m = a := by decide +kernel

private theorem wedge_zero (a : BitVec 4) (i j : Fin 4) : wedge a 0 i j = 0 := by
  simp only [wedge, coord_zero, mul_zero, add_zero]

private theorem wedge_self (a : BitVec 4) (i j : Fin 4) : wedge a a i j = 0 := by
  unfold wedge
  rw [mul_comm (coord a j), add_self_eq_zero]

private theorem wedge_of_pair_relations (a b c m n p : BitVec 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (h₁ : ∀ i j, wedge b m i j + wedge a n i j = 0)
    (h₂ : ∀ i j, wedge c m i j + wedge a p i j = 0) :
    ∀ i j, wedge a m i j = 0 := by
  have hba : b ≠ a ^^^ c := fun h => habc (by
    simpa [← BitVec.xor_assoc] using congrArg (fun x => a ^^^ x) h)
  have hxor : a ^^^ b ≠ a ^^^ c := fun h => hbc ((BitVec.xor_right_inj a).mp h)
  have hmb := mem_plane_of_det_zero a b m ha hb hab
    (det_of_wedge_pair a b m n h₁ 0 1 2) (det_of_wedge_pair a b m n h₁ 0 1 3)
    (det_of_wedge_pair a b m n h₁ 0 2 3) (det_of_wedge_pair a b m n h₁ 1 2 3)
  have hmc := mem_plane_of_det_zero a c m ha hc hac
    (det_of_wedge_pair a c m p h₂ 0 1 2) (det_of_wedge_pair a c m p h₂ 0 1 3)
    (det_of_wedge_pair a c m p h₂ 0 2 3) (det_of_wedge_pair a c m p h₂ 1 2 3)
  have hm : m = 0 ∨ m = a := by
    rcases hmb with h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hbc h).elim
      · exact (hba h).elim
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (habc h).elim
      · exact (hxor h).elim
  rcases hm with rfl | rfl
  · exact wedge_zero _
  · exact wedge_self _

/-- Two distinct nonzero directions detect the second layer from their
translation differences into the third layer. -/
theorem mem_second_of_two_deltas_mem_third (a b : BitVec 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (v : Vector)
    (hv₁ : delta a v ∈ third) (hv₂ : delta b v ∈ third) : v ∈ second := by
  have ht := total_eq_zero_of_delta_mem_second ha ((mem_third _).mp hv₁).1
  have hw (d : BitVec 4) (hd : delta d v ∈ third) (i j : Fin 4) :
      wedge d (coordCode (linear v)) i j = 0 := by
    simpa only [quadratic_delta, ht, mul_zero, add_zero, wedge, coord_coordCode] using
      (mem_third _).mp hd |>.2 i j
  have h₁ := mem_line_of_wedge_zero a (coordCode (linear v)) ha
    (hw a hv₁ 0 1) (hw a hv₁ 0 2) (hw a hv₁ 0 3) (hw a hv₁ 1 2) (hw a hv₁ 1 3) (hw a hv₁ 2 3)
  have h₂ := mem_line_of_wedge_zero b (coordCode (linear v)) hb
    (hw b hv₂ 0 1) (hw b hv₂ 0 2) (hw b hv₂ 0 3) (hw b hv₂ 1 2) (hw b hv₂ 1 3) (hw b hv₂ 2 3)
  have hz : coordCode (linear v) = 0 := h₁.elim id fun h => h₂.resolve_right (fun h' => hab (h.symm.trans h'))
  refine (mem_second _).mpr ⟨ht, fun i => ?_⟩
  rw [← coord_coordCode (linear v) i, hz, coord_zero]

/-- Two mixed residues in the third layer force the outside square into that
layer when the three directions are linearly independent. -/
theorem square_mem_third_of_mixed (a b c : BitVec 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (u v w : Vector) (hu : delta a u ∈ second) (hv : delta b v ∈ second) (hw : delta c w ∈ second)
    (h₁ : delta b u + delta a v ∈ third) (h₂ : delta c u + delta a w ∈ third) :
    delta a u ∈ third := by
  have htu := total_eq_zero_of_delta_mem_second ha hu
  have htv := total_eq_zero_of_delta_mem_second hb hv
  have htw := total_eq_zero_of_delta_mem_second hc hw
  have h := wedge_of_pair_relations a b c (coordCode (linear u)) (coordCode (linear v))
    (coordCode (linear w)) ha hb hc hab hac hbc habc
  have h₁' : ∀ i j, wedge b (coordCode (linear u)) i j + wedge a (coordCode (linear v)) i j = 0 := by
    intro i j
    simpa only [wedge, coord_coordCode, quadratic_add, quadratic_delta, htu, htv, mul_zero, add_zero] using
      (mem_third _).mp h₁ |>.2 i j
  have h₂' : ∀ i j, wedge c (coordCode (linear u)) i j + wedge a (coordCode (linear w)) i j = 0 := by
    intro i j
    simpa only [wedge, coord_coordCode, quadratic_add, quadratic_delta, htu, htw, mul_zero, add_zero] using
      (mem_third _).mp h₂ |>.2 i j
  refine (mem_third _).mpr ⟨hu, fun i j => ?_⟩
  simpa only [wedge, coord_coordCode, quadratic_delta, htu, mul_zero, add_zero] using h h₁' h₂' i j

#print axioms mem_second_of_two_deltas_mem_third
#print axioms square_mem_third_of_mixed

end Erdos1162.ElementarySixteenMoment
