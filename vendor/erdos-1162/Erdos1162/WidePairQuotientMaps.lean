module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.DualKernelSeparation
public import Erdos1162.ElementaryCompressionDualCapacity
public import Erdos1162.BinaryInducedPairCapacity
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.MinimalBlock
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

/-!
# Cold quotient-map comparison for pair systems

`original_pair_quotient_maps_le_cold`: for a transitive group `U` with minimal blocks of two points
and `s ≥ 5` blocks, there are `V ≤ S_s`, `D` and `t` with `(51/200) t ≤ ⌊s/2⌋/4 - 1/12` such that
`|OrbitQuotientMap J U| ≤ D 2^((51/200) t b) |OrbitQuotientMap J V|` for every exterior `J ≤ S_b`
with no subgroup of index at most `|U|` having more than `2^((51/200) b)` binary characters. The
flip kernel has a uniform character budget relative to the block action.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem many_pair_capacity_margin {s t : ℕ} (hs : 5 ≤ s)
    (h : (t:ℝ) ≤ 3*(s:ℝ)/8) : (51/200:ℝ)*t ≤ ((s/2:ℕ):ℝ)/4-1/12 := by
  have hf : (s:ℝ) ≤ 2*((s/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show s ≤ 2*(s/2)+1 by omega)
  by_cases hlarge : 8 ≤ s
  · have hsR : (8:ℝ) ≤ s := by exact_mod_cast hlarge
    linarith
  · have ht : 8*t ≤ 3*s := by
      exact_mod_cast (show (8:ℝ)*t ≤ 3*s by linarith)
    interval_cases s
    · have htR : (t:ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
      norm_num
      linarith
    · have htR : (t:ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
      norm_num
      linarith
    · have htR : (t:ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
      norm_num
      linarith

/-- The actual flip kernel of a marked pair system has a uniform character
budget relative to its original block action. -/
theorem original_pair_quotient_maps_le_cold {w s : ℕ} (hs : 5 ≤ s)
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hfibre : Nat.card B = 2)
    (hpoints : Nat.card (blockSystem U B) = s) :
    ∃ (V : Subgroup (Perm (Fin s))) (D : ℕ) (t : ℕ),
      (51/200:ℝ)*t ≤ ((s/2:ℕ):ℝ)/4-1/12 ∧
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), ¬ BinaryCharacterHotExterior (Nat.card U) J →
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          (D:ℝ)*(2:ℝ)^(((51/200:ℝ)*t)*b)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := inducedGroup U (blockSystem U B)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) T (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let β : U →* T := toInducedGroup U (blockSystem U B)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hβ : Function.Surjective β := toInducedGroup_surjective
  let φ : inducedGroup (stabilizer U B) B →* PUnit := 1
  let K := ((WreathProduct.map φ).comp ρ).ker
  have hker : β.ker = K := by
    ext g
    change ((ρ g).right = 1) ↔ (ρ g) ∈ (WreathProduct.map φ).ker
    rw [mem_ker_map]
    simp [φ]
  let : IsMulCommutative (Perm B) := Equiv.Perm.isMulCommutative_iff_card_le_two.mpr hfibre.le
  let : IsMulCommutative φ.ker := isMulCommutative_iff.mpr fun a b =>
    Subtype.ext (Subtype.ext (mul_comm a.val.val b.val.val))
  have hlocal (a : φ.ker) : a^2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    have h := pow_card_eq_one' (x := a.val.val)
    rwa [Nat.card_perm,hfibre,Nat.factorial_two] at h
  obtain ⟨hKab,hKpow⟩ := elementary_compression_kernel_properties ρ φ hρ hlocal
  let : IsMulCommutative K := hKab
  let : IsMulCommutative β.ker := hker ▸ hKab
  let := zmodModule hlocal
  let := zmodModule hKpow
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hcard : Nat.card φ.ker ≤ 2 := by
    calc
      _ ≤ Nat.card (inducedGroup (stabilizer U B) B) :=
        Nat.card_le_card_of_injective φ.ker.subtype φ.ker.subtype_injective
      _ ≤ Nat.card (Perm B) := Nat.card_le_card_of_injective (inducedGroup (stabilizer U B) B).subtype
        (inducedGroup (stabilizer U B) B).subtype_injective
      _ = 2 := by rw [Nat.card_perm,hfibre,Nat.factorial_two]
  have hdim : Module.finrank (ZMod 2) (Additive φ.ker) ≤ 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive φ.ker)
    rw [Nat.card_congr Additive.toMul,Nat.card_zmod] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (by simpa only [pow_one] using h.symm.le.trans hcard)
  let i := blockSystem.baseBlock U B
  let H := compressionCoordinateStabilizer ρ i
  let σ := elementaryCompressionStabilizerRep ρ φ hlocal i
  have hindex : H.index = s := (compressionCoordinateStabilizer_index ρ hβ i).trans hpoints
  obtain ⟨t,ht,hind⟩ := binary_induced_uniform_many_pairs H σ.dual (by rwa [hindex])
    (by rwa [Subspace.dual_finrank_eq])
  rw [hindex] at ht
  let e : β.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr hker
  have hsep : OrbitFibre.SeparatesKernelQuotients β (Multiplicative (ZMod 2)) t :=
    separates_of_dual_generators 2 β e (conjRepresentation K 2) id
      (fun g k => by rw [conjRepresentation_apply_eq_ofMul]; rfl)
      (elementary_compression_dual_uniform_of_induced_dual ρ φ hρ hβ hlocal hKpow i t hind)
  let f := (Finite.equivFinOfCardEq hpoints).permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := (Finite.equivFinOfCardEq hpoints).permCongrHom.injective.comp T.subtype_injective
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups β) * Nat.card β.ker ^ Group.rank T
  refine ⟨f.range,D,t,many_pair_capacity_margin hs ht,fun b J hc => ?_⟩
  let M : ℕ := ⌊(2:ℝ)^((51/200:ℝ)*b)⌋₊
  have htcard : Nat.card T ≤ Nat.card U := Nat.card_le_card_of_surjective β hβ
  have hchar (F : OrbitFibre J T) : Nat.card (F.exteriorKernel →* Multiplicative (ZMod 2)) ≤ M := by
    have ⟨hle,hi⟩ := exteriorKernel_index_le F
    exact Nat.le_floor (not_lt.mp fun hz => hc ⟨F.exteriorKernel,hle,hi.trans htcard,hz⟩)
  have hnat := quotient_maps_le_of_exterior_character_bound β hβ J hsep hchar
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hnat
  have hM : (M:ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b) := Nat.floor_le (by positivity)
  have hpow : (M:ℝ)^t ≤ (2:ℝ)^(((51/200:ℝ)*t)*b) := by
    apply (pow_le_pow_left₀ (by positivity) hM t).trans_eq
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ (D:ℝ)*(M:ℝ)^t*Nat.card (OrbitQuotientMap J f.range) := by
      exact_mod_cast hnat
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

end Erdos1162

/-- info: 'Erdos1162.original_pair_quotient_maps_le_cold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.original_pair_quotient_maps_le_cold
