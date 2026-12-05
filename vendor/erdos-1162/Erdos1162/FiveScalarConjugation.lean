module

public import Erdos1162.ActualTwoBlockWreath
public import Erdos1162.TwoFiveAffineInvariantLine
public import Erdos1162.ElementaryWreathCharacterChart
public import Erdos1162.CyclicMonomialCapacity
public import Erdos1162.ExteriorKernelCharacterBudget
public import Mathlib.Data.ZMod.Aut

/-!
# Scalar coordinates for a normal five-cycle

For `R ≤ S₅` with a normal subgroup `P` of order five, `five_cycle_scalar_chart` identifies `P` with
the additive group of `ZMod 5` and realizes conjugation through a scalar character with kernel `P`.
For a finite group `U` with a two-block wreath chart over `R`,
`two_block_affine_character_comparison` compares orbit quotient maps from `J ≤ S_b` to `U` and to
its quotient by the translation kernel at cost `D·5^{⌊b/5⌋}`. If the two-coordinate representation
is irreducible, that kernel has no proper nontrivial subgroup normal in `U`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open WreathProduct

private def autTransport {G : Type} [Group G] (e : G ≃* Multiplicative (ZMod 5)) :
    MulAut G →* Multiplicative (AddAut (ZMod 5)) where
  toFun a := (e.symm.trans (a.trans e)).toAdditive
  map_one' := by
    apply AddEquiv.ext
    intro x
    change (e (e.symm (.ofAdd x))).toAdd = x
    rw [e.apply_symm_apply]
    rfl
  map_mul' a b := by
    apply AddEquiv.ext
    intro x
    change (e (a (b (e.symm (.ofAdd x))))).toAdd =
      (e (a (e.symm (e (b (e.symm (.ofAdd x))))))).toAdd
    rw [e.symm_apply_apply]

private theorem autTransport_injective {G : Type} [Group G] (e : G ≃* Multiplicative (ZMod 5)) :
    Function.Injective (autTransport e) := by
  intro a b h
  apply MulEquiv.ext
  intro x
  have hx := congrArg (fun z : AddAut (ZMod 5) => z (e x).toAdd) h
  change (e (a (e.symm (e x)))).toAdd = (e (b (e.symm (e x)))).toAdd at hx
  rw [e.symm_apply_apply] at hx
  exact e.injective (Multiplicative.toAdd.injective hx)

variable [Fact (Nat.Prime 5)]

/-- Choose a five-cycle coordinate in which conjugation by the actual
component becomes scalar multiplication by its quotient image. -/
theorem five_cycle_scalar_chart (R : Subgroup (Perm (Fin 5)))
    (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5) :
    ∃ (e : P ≃* Multiplicative (ZMod 5)) (ψ : R →* (ZMod 5)ˣ),
      ψ.ker = P ∧ ∀ r k, (e (MulAut.conjNormal r k)).toAdd =
        affineFiveScalarRepresentation (ψ r) (e k).toAdd := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let e : P ≃* Multiplicative (ZMod 5) := mulEquivOfCyclicCardEq (by
    rw [hP,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  let eu : Multiplicative (AddAut (ZMod 5)) ≃* (ZMod 5)ˣ := (ZMod.AddAutEquivUnits 5).toMultiplicative
  let j := eu.toMonoidHom.comp (autTransport e)
  have hj : Function.Injective j := eu.injective.comp (autTransport_injective e)
  let ψ := j.comp (MulAut.conjNormal (H := P))
  refine ⟨e,ψ,?_,?_⟩
  · ext g
    change j (MulAut.conjNormal g) = 1 ↔ g ∈ P
    rw [← map_one j,hj.eq_iff]
    have hcentral := centralizer_eq_self_of_card_eq_prime (by decide : Nat.Prime 5) P hP
    constructor
    · intro h
      apply hcentral ▸ Subgroup.mem_centralizer_iff.mpr
      intro a ha
      have hh := congrArg (fun f : MulAut P => (f ⟨a,ha⟩).val) h
      change g*a*g⁻¹ = a at hh
      have hh' := congrArg (fun y => y*g) hh
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using hh'.symm
    · intro h
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change g*a.val*g⁻¹ = a.val
      have h' : g ∈ Subgroup.centralizer (P : Set R) := hcentral.symm ▸ h
      rw [← Subgroup.mem_centralizer_iff.mp h' a.val a.property,mul_assoc,mul_inv_cancel,mul_one]
  · intro r k
    have h := congrArg (fun σ : AddAut (ZMod 5) => σ (e k).toAdd)
      ((ZMod.AddAutEquivUnits 5).symm_apply_apply (autTransport e (MulAut.conjNormal r)))
    change ((ψ r).val * (e k).toAdd) = (e (MulAut.conjNormal r (e.symm (e k)))).toAdd at h
    rw [e.symm_apply_apply] at h
    exact h.symm


/-- The full affine two-block character lift costs one five-character of
the exterior kernel, shared across normal quotient axes. -/
theorem two_block_affine_character_comparison
    {U : Type} [Group U] [Finite U] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (ψ : R →* (ZMod 5)ˣ)
    (e : ψ.ker ≃* Multiplicative (ZMod 5))
    (hτ : ∀ r k, (e (MulAut.conjNormal r k)).toAdd =
      affineFiveScalarRepresentation (ψ r) (e k).toAdd) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        D*5^(b/5)*Nat.card (OrbitQuotientMap J (U ⧸ ((WreathProduct.map ψ).comp B.hom).ker)) := by
  let K := ((WreathProduct.map ψ).comp B.hom).ker
  let Q := U ⧸ K
  let π : U →* Q := QuotientGroup.mk' K
  let φ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)
  let τ := affineFiveScalarRepresentation
  obtain ⟨u,hu⟩ := B.top_surjective (Equiv.swap 0 1)
  have hswap : (φ (π u)).right = Equiv.swap 0 1 := hu
  have hcycle : ∀ i : Fin 2, ∃ n : ℕ, (φ (π u)).right^n • 0 = i := by
    intro i
    rw [hswap]
    fin_cases i
    · exact ⟨0,by decide⟩
    · exact ⟨1,by decide⟩
  have hgen := (cyclic_wreath_scalar_uniform φ τ (π u) 0 hcycle).2
  have hsep := elementary_wreath_separates_of_ambient_dual B.hom ψ e τ hτ B.injective hgen
  let eK₀ := elementaryWreathKernelEquiv B.hom ψ e τ hτ B.injective
  let j : π.ker ≃* K := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let eK := j.trans eK₀
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr (fun x y =>
    eK.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q,?_⟩
  intro b J
  simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
    (QuotientGroup.mk'_surjective K) J hsep (fun F =>
      permutation_prime_character_card_le (by decide : Nat.Prime 5) F.exteriorKernel)


/-- When the two-coordinate scalar representation has no proper nonzero
subrepresentation, neither does the actual normal translation kernel. -/
theorem two_block_translation_minimal_of_scalar_irreducible
    {U : Type} [Group U] (R : Subgroup (Perm (Fin 5))) (B : ActualTwoBlockWreathChart U R)
    (ψ : R →* (ZMod 5)ˣ) (e : ψ.ker ≃* Multiplicative (ZMod 5))
    (hτ : ∀ r k, (e (MulAut.conjNormal r k)).toAdd =
      affineFiveScalarRepresentation (ψ r) (e k).toAdd)
    (h : ∀ M : Subrepresentation (wreathCoordinateRepresentation
        (QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)) affineFiveScalarRepresentation),
      M.toSubmodule = ⊥ ∨ M.toSubmodule = ⊤)
    (N : Subgroup U) [N.Normal] (hN : N ≤ ((WreathProduct.map ψ).comp B.hom).ker) :
    N = ⊥ ∨ N = ((WreathProduct.map ψ).comp B.hom).ker := by
  let K := ((WreathProduct.map ψ).comp B.hom).ker
  let f := vectorKernelCoordinates B.hom ψ e
  have hf := vectorKernelCoordinates_injective B.hom ψ e B.injective
  let S₀ : AddSubgroup (Fin 2 → ZMod 5) := ((N.subgroupOf K).map f).toAddSubgroup
  let S := S₀.toZModSubmodule 5
  let M : Subrepresentation (wreathCoordinateRepresentation
      (QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)) affineFiveScalarRepresentation) := by
    refine ⟨S,?_⟩
    intro g v hv
    change Multiplicative.ofAdd v ∈ (N.subgroupOf K).map f at hv
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp hv
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective K g
    have hm : MulAut.conjNormal a x ∈ N.subgroupOf K :=
      (inferInstance : N.Normal).conj_mem x.val hx a
    refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal a x,hm,?_⟩
    have hxv : (f x).toAdd = v := congrArg Multiplicative.toAdd he
    apply Multiplicative.toAdd.injective
    change (f (MulAut.conjNormal a x)).toAdd =
      wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom))
        affineFiveScalarRepresentation g v
    rw [← ha,← hxv]
    exact vectorKernelCoordinates_conj B.hom ψ e affineFiveScalarRepresentation hτ a x
  rcases h M with hbot | htop
  · left
    apply le_antisymm ?_ bot_le
    intro x hx
    let k : K := ⟨x,hN hx⟩
    have hm : (f k).toAdd ∈ M.toSubmodule :=
      Subgroup.mem_map_of_mem f (show k ∈ N.subgroupOf K from hx)
    rw [hbot,Submodule.mem_bot] at hm
    have hfk : f k = 1 := Multiplicative.toAdd.injective hm
    have hk : k = 1 := hf (hfk.trans f.map_one.symm)
    exact congrArg Subtype.val hk
  · right
    apply le_antisymm hN
    intro x hx
    let k : K := ⟨x,hx⟩
    have hm : (f k).toAdd ∈ M.toSubmodule := htop.symm ▸ Submodule.mem_top
    change f k ∈ (N.subgroupOf K).map f at hm
    obtain ⟨k',hk',hkk⟩ := Subgroup.mem_map.mp hm
    have he := hf hkk
    change k'.val ∈ N at hk'
    rwa [he] at hk'

end Erdos1162

/-- info: 'Erdos1162.five_cycle_scalar_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.five_cycle_scalar_chart
