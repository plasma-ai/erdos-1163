module

public import Erdos1162.QuartetTernaryChart
public import Erdos1162.WreathCoordinateInducedDual
public import Erdos1162.PrimeCharacterBound
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.JointCharacterBudget
public import Erdos1162.ComparedOrbitDeletion

/-!
# Character comparison for triple-block actions

For transitive `U ≤ S_w` with a minimal triple block and `v` translates, assume
`TripleBlockLineCapacity 2 v t₂` and `TripleBlockLineCapacity 3 v t₃`. Then some `V ≤ S_v` and `D`
give `|OrbitQuotientMap J U| ≤ D M₂^t₂ M₃^t₃ |OrbitQuotientMap J V|` for every `J ≤ S_b`, where
`M_p` bounds the homomorphisms to `C_p` from each `F ≤ J` of index at most `|U|`. If `t₃ ≤ t₂` and
`2^(β b)` bounds those binary character counts, `triple_block_joint_character_weight` replaces the
factor by `A 2^((β(t₂-t₃)+(8/15)t₃)b)`, with `β = 1/2` always available.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

local instance tripleBlockLineComparisonPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance tripleBlockLineComparisonPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private noncomputable def binaryScalarKernelEquiv :
    (1 : ℤˣ →* PUnit.{1}).ker ≃* Multiplicative (ZMod 2) := by
  have hcard : Nat.card (1 : ℤˣ →* PUnit.{1}).ker = 2 := by
    rw [show (1 : ℤˣ →* PUnit.{1}).ker = ⊤ by ext; simp, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  let : IsCyclic (1 : ℤˣ →* PUnit.{1}).ker := isCyclic_of_prime_card hcard
  exact mulEquivOfCyclicCardEq (by rw [hcard,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])

private theorem binaryScalarKernelEquiv_conj (g : ℤˣ) (k : (1 : ℤˣ →* PUnit.{1}).ker) :
    (binaryScalarKernelEquiv (MulAut.conjNormal g k)).toAdd =
      (Representation.trivial (ZMod 2) PUnit.{1} (ZMod 2)) ((1 : ℤˣ →* PUnit.{1}) g)
        (binaryScalarKernelEquiv k).toAdd := by
  have hk : MulAut.conjNormal g k = k := by
    apply Subtype.ext
    change g*k.val*g⁻¹ = k.val
    rw [mul_comm g,mul_assoc,mul_inv_cancel,mul_one]
  rw [hk]
  rfl

/-- Bounds at induced sources of dimension at most one and the stated stabilizer index. -/
def TripleBlockLineCapacity (p : ℕ) [Fact p.Prime] (v t : ℕ) : Prop :=
  ∀ {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup A) (σ : Representation (ZMod p) H V),
    H.index = v → Module.finrank (ZMod p) V ≤ 1 →
      SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ) t

private theorem wreath_line_dual_of_index_capacity {p v t : ℕ} [Fact p.Prime]
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Group Q] [MulAction Q I]
    [IsPretransitive Q I] (ρ : A →* WreathProduct D Q I)
    (τ : Representation (ZMod p) D (ZMod p)) (i : I) (htop : Function.Surjective (wreathTopHom ρ))
    (hsize : Nat.card I = v) (hcap : TripleBlockLineCapacity p v t) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ τ).dual t := by
  let H := compressionCoordinateStabilizer ρ i
  let σ := wreathCoordinateStabilizerRepresentation ρ τ i
  have hindex : H.index = v := (compressionCoordinateStabilizer_index ρ htop i).trans hsize
  have hdim : Module.finrank (ZMod p) (Module.Dual (ZMod p) (ZMod p)) ≤ 1 := by
    simpa only [Subspace.dual_finrank_eq,CommSemiring.finrank_self] using Nat.le_refl 1
  have hgen : SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ.dual) t :=
    hcap H σ.dual hindex hdim
  exact wreath_coordinate_dual_uniform_of_induced ρ τ i htop hgen

set_option maxHeartbeats 1600000 in
/-- The original triple-block action has a character comparison over its
actual block top, with capacities for each elementary compression layer. -/
theorem triple_block_quotient_maps_le_of_line_capacity {w v t₂ t₃ : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 3) (hblocks : Nat.card (blockSystem U B) = v)
    (hcap₂ : TripleBlockLineCapacity 2 v t₂) (hcap₃ : TripleBlockLineCapacity 3 v t₃) :
    ∃ (V : Subgroup (Perm (Fin v))) (D : ℕ), ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let e := Finite.equivFinOfCardEq hsize
  let f := e.permCongrHom.toMonoidHom.comp (inducedGroup (stabilizer U B) B).subtype
  let L := f.range
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let φ := f.rangeRestrict
  have hφ : Function.Injective φ := fun a b h => hf (congrArg Subtype.val h)
  have hL : 3 ∣ Nat.card L := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, ← hsize,
      ← index_stabilizer_of_transitive (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)]
    exact (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)).index_dvd_card
  let ρ₀ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let ρ := (WreathProduct.map φ).comp ρ₀
  have hρ : Function.Injective ρ := by
    intro a b h
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext i
      exact hφ (congrArg (fun z => z.left i) h)
    · have hright := congrArg (fun z => z.right) h
      exact hright
  let σ := Perm.sign.comp L.subtype
  let ψ : ℤˣ →* PUnit.{1} := 1
  let K₃ := ((WreathProduct.map σ).comp ρ).ker
  let R := U ⧸ K₃
  let ρ₁ := QuotientGroup.kerLift ((WreathProduct.map σ).comp ρ)
  let π₃ : U →* R := QuotientGroup.mk' K₃
  let K₂ := ((WreathProduct.map ψ).comp ρ₁).ker
  let T := R ⧸ K₂
  let π₂ : R →* T := QuotientGroup.mk' K₂
  let ρ₂ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp ρ₁)
  let τ := Representation.trivial (ZMod 2) PUnit.{1} (ZMod 2)
  have htop₃ : Function.Surjective (wreathTopHom ρ₁) := by
    intro k
    obtain ⟨g,hg⟩ := toInducedGroup_surjective k
    exact ⟨π₃ g,hg⟩
  have htop₂ : Function.Surjective (wreathTopHom ρ₂) := by
    intro k
    obtain ⟨g,hg⟩ := toInducedGroup_surjective k
    exact ⟨π₂ (π₃ g),hg⟩
  have hgen₃ := wreath_line_dual_of_index_capacity ρ₁ quartetTernaryRepresentation
    (blockSystem.baseBlock U B) htop₃ hblocks hcap₃
  have hgen₂ := wreath_line_dual_of_index_capacity ρ₂ τ (blockSystem.baseBlock U B) htop₂ hblocks hcap₂
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K₃)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL) hρ)
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K₂)).trans
    (elementaryWreathKernelEquiv ρ₁ ψ binaryScalarKernelEquiv τ
      binaryScalarKernelEquiv_conj (QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ)))
  let : IsMulCommutative π₃.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  let : IsMulCommutative π₂.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  have hsep₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL) hρ hgen₃
  have hsep₂ := elementary_wreath_separates_of_ambient_dual ρ₁ ψ binaryScalarKernelEquiv τ
    binaryScalarKernelEquiv_conj (QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ))
    hgen₂
  let eTop := Finite.equivFinOfCardEq hblocks
  let l := eTop.permCongrHom.toMonoidHom.comp
    ((inducedGroup U (blockSystem U B)).subtype.comp (wreathTopHom ρ₂))
  have hl : Function.Injective l := by
    intro a b h
    apply QuotientGroup.kerLift_injective ((WreathProduct.map ψ).comp ρ₁)
    apply SemidirectProduct.ext
    · funext i
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      exact eTop.permCongrHom.injective h
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups π₃) * Nat.card π₃.ker ^ Group.rank R
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π₂) * Nat.card π₂.ker ^ Group.rank T
  let d := Nat.card U
  refine ⟨l.range,D₃*D₂,fun b M₂ M₃ J hcap => ?_⟩
  have hR : Nat.card R ≤ d :=
    Nat.card_le_card_of_surjective π₃ (QuotientGroup.mk'_surjective K₃)
  have hT : Nat.card T ≤ d :=
    (Nat.card_le_card_of_surjective π₂ (QuotientGroup.mk'_surjective K₂)).trans hR
  have h₃ := quotient_maps_le_of_exterior_character_bound π₃ (QuotientGroup.mk'_surjective K₃)
    J hsep₃ (M := M₃) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcap _ hle (hi.trans hR)).2)
  have h₂ := quotient_maps_le_of_exterior_character_bound π₂ (QuotientGroup.mk'_surjective K₂)
    J hsep₂ (M := M₂) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcap _ hle (hi.trans hT)).1)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hl)] at h₂
  change _ ≤ D₃*M₃^t₃*Nat.card (OrbitQuotientMap J R) at h₃
  change _ ≤ D₂*M₂^t₂*Nat.card (OrbitQuotientMap J l.range) at h₂
  exact (h₃.trans (Nat.mul_le_mul_left _ h₂)).trans_eq (by ac_rfl)

/-- Combining a bounded binary charge with the shared ternary charge
keeps the full literal top as comparator. -/
theorem triple_block_joint_character_weight {w v t₂ t₃ D : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (ht : t₃ ≤ t₂) (β : ℝ)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^(β*b)) →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        A*(2:ℝ)^((β*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := 2^d*3^d
  let k := t₂-t₃
  have hk : t₂ = k+t₃ := (Nat.sub_add_cancel ht).symm
  refine ⟨(D:ℝ)*(C:ℝ)^t₃,by positivity,fun b J hCold => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  let q : ℝ := (2:ℝ)^(β*b)
  let L := min M₂ ⌊q⌋₊
  have hcap (F : Subgroup (Perm (Fin b))) (hF : F ≤ J) (hi : F.relIndex J ≤ d) :
      Nat.card (F →* Multiplicative (ZMod 2)) ≤ L ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃ :=
    ⟨le_min (hchar F hF hi).1 (Nat.le_floor (hCold F hF hi)),(hchar F hF hi).2⟩
  have hL₀ : (L:ℝ) ≤ (⌊q⌋₊:ℝ) := by exact_mod_cast min_le_right M₂ ⌊q⌋₊
  have hL : (L:ℝ) ≤ q := hL₀.trans (Nat.floor_le (by positivity))
  have hpair₀ : L*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul ((min_le_left _ _).trans hM₂) hM₃).trans_eq
    dsimp only [C]
    ring
  have hpair : (L:ℝ)*M₃ ≤ (C:ℝ)*(2:ℝ)^((8/15:ℝ)*b) := by
    have hh : (L:ℝ)*M₃ ≤ (C:ℝ)*((A₂*A₃:ℕ):ℝ) := by exact_mod_cast hpair₀
    exact hh.trans (mul_le_mul_of_nonneg_left
      (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) (by positivity))
  have hcost : (L:ℝ)^t₂*(M₃:ℝ)^t₃ ≤ (C:ℝ)^t₃*
      (2:ℝ)^((β*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b) := by
    calc
      _ = (L:ℝ)^k*((L:ℝ)*(M₃:ℝ))^t₃ := by
        rw [hk,pow_add,mul_pow,mul_assoc]
      _ ≤ q^k*((C:ℝ)*(2:ℝ)^((8/15:ℝ)*b))^t₃ :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hL k)
          (pow_le_pow_left₀ (by positivity) hpair t₃) (by positivity) (by positivity)
      _ = _ := by
        dsimp only [q]
        rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
        congr 2
        dsimp only [k]
        ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(L:ℝ)^t₂*(M₃:ℝ)^t₃*Nat.card (OrbitQuotientMap J V) := by
    exact_mod_cast hcomp b L M₃ J hcap
  rw [mul_assoc (D:ℝ) ((L:ℝ)^t₂) ((M₃:ℝ)^t₃)] at hreal
  have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D))
    (Nat.cast_nonneg (Nat.card (OrbitQuotientMap J V)) : 0 ≤ (Nat.card (OrbitQuotientMap J V):ℝ))
  exact hreal.trans (by simpa only [mul_assoc] using hscaled)

theorem permutation_binary_character_slope {b : ℕ} (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
  have hh := permutation_prime_character_card_le (by decide : Nat.Prime 2) F
  apply (show _ ≤ (2:ℝ)^(b/2:ℕ) by exact_mod_cast hh).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb : 2*(b/2) ≤ b := by omega
  have hr : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast hb
  linarith only [hr]

end Erdos1162

/-- info: 'Erdos1162.triple_block_quotient_maps_le_of_line_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.triple_block_quotient_maps_le_of_line_capacity

/-- info: 'Erdos1162.triple_block_joint_character_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.triple_block_joint_character_weight
