module

public import Erdos1162.MinimalBlock
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.CyclicFourCharacterBudget
public import Erdos1162.CyclicMonomialCapacity
public import Erdos1162.ElementaryWreathCharacterChart
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.NumberedGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-!
# Five-label comparison for ten-point actions with blocks of size two

For a transitive subgroup `U` of `S_10` with a minimal block of size two,
`five_pair_ten_quotient_maps_le` finds a five-point group `T` and a constant `D` with
`|OrbitQuotientMap J U| ≤ D·2^{⌊b/2⌋}·|OrbitQuotientMap J T|` for every `J ≤ S_b`. The correlated
binary kernel over the five blocks costs one exterior character, and every `J ≤ S_b` has at most
`2^{⌊b/2⌋}` binary characters.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private abbrev C2 := Multiplicative (ZMod 2)
private abbrev P2 := Perm (Fin 2)
private abbrev PairTrivialGroup := PUnit.{1}

private def binaryToCyclicFour : C2 →* MulZMod4 where
  toFun x := if x = 1 then 1 else Multiplicative.ofAdd (2 : ZMod 4)
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem binaryToCyclicFour_injective : Function.Injective binaryToCyclicFour := by
  decide +kernel

private theorem binary_exterior_characters_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* C2) ≤ 2^(b/2) := by
  let : Finite (J →* MulZMod4) := Finite.of_injective
    (fun f : J →* MulZMod4 => (f : J → MulZMod4)) DFunLike.coe_injective
  apply (Nat.card_le_card_of_injective (fun f : J →* C2 => binaryToCyclicFour.comp f) ?_).trans
    (card_hom_mulZMod4_le J)
  intro f g h
  ext x
  exact binaryToCyclicFour_injective (DFunLike.congr_fun h x)

private def pairTrivial : P2 →* PairTrivialGroup := 1

private noncomputable def pairKernelEquiv : pairTrivial.ker ≃* C2 := by
  have hker : pairTrivial.ker = ⊤ := by ext; simp [pairTrivial]
  let e : pairTrivial.ker ≃* P2 :=
    (MulEquiv.subgroupCongr hker).trans Subgroup.topEquiv
  have hc : Nat.card P2 = 2 := by rw [Nat.card_perm,Nat.card_fin]; decide
  let : IsCyclic pairTrivial.ker := isCyclic_of_prime_card (by
    rw [Nat.card_congr e.toEquiv,hc])
  apply mulEquivOfCyclicCardEq
  rw [Nat.card_congr e.toEquiv,hc,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

private theorem pairKernelEquiv_conj (d : P2) (k : pairTrivial.ker) :
    (pairKernelEquiv (MulAut.conjNormal d k)).toAdd =
      (1 : Representation (ZMod 2) PairTrivialGroup (ZMod 2)) (pairTrivial d) (pairKernelEquiv k).toAdd := by
  have hc : ∀ a b : P2, a*b = b*a := by decide +kernel
  have hk : MulAut.conjNormal d k = k := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply]
    rw [hc d k.val,mul_assoc,mul_inv_cancel,mul_one]
  rw [hk]
  rfl

private theorem five_point_has_transitive_cycle {I : Type} [Fintype I]
    (T : Subgroup (Perm I)) [IsPretransitive T I] (hI : Nat.card I = 5) (i₀ : I) :
    ∃ q : T, ∀ i, ∃ n : ℕ, q^n • i₀ = i := by
  classical
  have hd : 5 ∣ Nat.card T := by
    have h := Subgroup.index_dvd_card (stabilizer T i₀)
    rwa [index_stabilizer_of_transitive,hI] at h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have hg' : orderOf (g : Perm I) = Fintype.card I := by
    simpa only [Subgroup.orderOf_coe,← Nat.card_eq_fintype_card,hI] using hg
  have hp : (Fintype.card I).Prime := by
    rw [← Nat.card_eq_fintype_card,hI]
    exact Fact.out
  have hcyc : (g : Perm I).IsCycle := Perm.isCycle_of_prime_order'' hp hg'
  have hall : (g : Perm I).support = Finset.univ :=
    Finset.eq_univ_of_card _ (hcyc.orderOf.symm.trans hg')
  have hmove (x : I) : (g : Perm I) x ≠ x := by
    apply Perm.mem_support.mp
    rw [hall]
    exact Finset.mem_univ _
  refine ⟨g,fun i => ?_⟩
  obtain ⟨m,hm⟩ := hcyc.exists_pow_eq (hmove i₀) (hmove i)
  exact ⟨m,hm⟩

private theorem five_pair_wreath_quotient_maps_le {A I : Type} [Group A] [Finite A]
    [Fintype I] [Nonempty I] (T : Subgroup (Perm I)) [IsPretransitive T I]
    (hI : Nat.card I = 5) (ρ : A →* WreathProduct P2 T I)
    (hρ : Function.Injective ρ) (hTop : Function.Surjective (wreathTopHom ρ)) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := ((WreathProduct.map pairTrivial).comp ρ).ker
  let R := A ⧸ K
  let π : A →* R := QuotientGroup.mk' K
  let φ := QuotientGroup.kerLift ((WreathProduct.map pairTrivial).comp ρ)
  let τ : Representation (ZMod 2) PairTrivialGroup (ZMod 2) := 1
  let q := wreathTopHom φ
  have hright (a : A) : q (π a) = wreathTopHom ρ a := rfl
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨a,ha⟩ := hTop t
    exact ⟨π a,(hright a).trans ha⟩
  have hi : Function.Injective q := by
    intro a b he
    apply QuotientGroup.kerLift_injective ((WreathProduct.map pairTrivial).comp ρ)
    apply SemidirectProduct.ext
    · funext i
      exact Subsingleton.elim _ _
    · exact he
  let e := MulEquiv.ofBijective q ⟨hi,hq⟩
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨t,ht⟩ := five_point_has_transitive_cycle T hI i₀
  obtain ⟨r,hr⟩ := hq t
  have hgen := (cyclic_wreath_scalar_uniform φ τ r i₀ (by
    intro i
    change ∃ n : ℕ, q r^n • i₀ = i
    rw [hr]
    exact ht i)).2
  have hsep := elementary_wreath_separates_of_ambient_dual ρ pairTrivial pairKernelEquiv τ
    pairKernelEquiv_conj hρ hgen
  let eK₀ : K ≃* Multiplicative
      (elementaryWreathSubrepresentation ρ pairTrivial pairKernelEquiv τ pairKernelEquiv_conj).toSubmodule :=
    elementaryWreathKernelEquiv ρ pairTrivial pairKernelEquiv τ pairKernelEquiv_conj hρ
  let j : π.ker ≃* K := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let eK := j.trans eK₀
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr (fun x y =>
    eK.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R,?_⟩
  intro b J
  rw [← orbit_quotient_maps_congr J e]
  simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
    (QuotientGroup.mk'_surjective K) J hsep (fun F => binary_exterior_characters_le F.exteriorKernel)

/-- An original two-point block in a transitive ten-point action gives
a five-label quotient. The cost of the correlated binary kernel is
one exterior character. -/
theorem five_pair_ten_quotient_maps_le (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] {x : Fin 10} {B : Set (Fin 10)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 2) :
    ∃ (T : Subgroup (Perm (Fin 5))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T) := by
  classical
  let F := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let e := Finite.equivFinOfCardEq hsize
  let f : inducedGroup (stabilizer U B) B →* P2 :=
    e.permCongrHom.toMonoidHom.comp (inducedGroup (stabilizer U B) B).subtype
  have hf : Function.Injective f :=
    e.permCongrHom.injective.comp (inducedGroup (stabilizer U B) B).subtype_injective
  let T := inducedGroup U (blockSystem U B)
  let ρ := (WreathProduct.map (Q := T) (I := blockSystem U B) f).comp F
  have hρ : Function.Injective ρ := by
    intro a b he
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext i
      apply hf
      exact congrArg (fun z : WreathProduct P2 T (blockSystem U B) => z.left i) he
    · exact congrArg (fun z : WreathProduct P2 T (blockSystem U B) => z.right) he
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  have hs : Nat.card (blockSystem U B) = 5 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  have htop : Function.Surjective (wreathTopHom ρ) := toInducedGroup_surjective
  obtain ⟨D,hD⟩ := five_pair_wreath_quotient_maps_le T hs ρ hρ htop
  let t := numberedGroupEquiv T (Finite.equivFinOfCardEq hs)
  refine ⟨numberedGroup T (Finite.equivFinOfCardEq hs),D,fun b J => ?_⟩
  rw [← orbit_quotient_maps_congr J t]
  exact hD b J

end Erdos1162

/-- info: 'Erdos1162.five_pair_ten_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.five_pair_ten_quotient_maps_le
