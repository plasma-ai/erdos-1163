module

public import Erdos1162.FourPairInvariantCharacters
public import Erdos1162.MinimalBlock
public import Erdos1162.NumberedGroup
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.ComparedOrbitDeletion
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Character comparison for the four-pair flip kernel

For a transitive eight-point group `U` with a minimal pair whose translates carry an action
containing `A₄`, each invariant subgroup of the flip kernel is cut out by the conjugates of a
suitable binary character. `four_pair_kernel_character_comparison` gives a four-point group `P` and
a constant `A` with `|OrbitQuotientMap J U| ≤ A·M·|OrbitQuotientMap J P|` whenever `M` bounds the
binary character counts on subgroups of index at most `|U|` in `J`.
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private abbrev C := Multiplicative (ZMod 2)

private theorem component_embeds_binary {X : Type} [Finite X] (hf : Nat.card X = 2)
    (G : Subgroup (Perm X)) : ∃ f : G →* C, Function.Injective f := by
  have hd : Nat.card G ∣ 2 := by simpa only [Nat.card_perm,hf,Nat.factorial_two]
    using G.card_subgroup_dvd_card
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · let : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩
  · let : IsCyclic G := isCyclic_of_prime_card h
    let e : G ≃* C := mulEquivOfCyclicCardEq
      (by rw [h,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    exact ⟨e.toMonoidHom,e.injective⟩

/-- The actual four-pair flip kernel embeds equivariantly in the four binary
coordinates, with the alternating permutations acting on its conjugates. -/
private theorem four_pair_flip_code (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B) (hf : Nat.card B = 2)
    (e : blockSystem U B ≃ Fin 4)
    (ha : alternatingGroup (Fin 4) ≤ numberedGroup (inducedGroup U (blockSystem U B)) e) :
    let π := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict
    ∃ r : π.ker →* FourPairSigns, Function.Injective r ∧
      ∀ p : Perm (Fin 4), p.sign = 1 → ∃ a : U, ∀ k : π.ker,
        r (MulAut.conjNormal a k) = r k ∘ p := by
  let π := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict
  obtain ⟨g⟩ : Nonempty (Transversal U hB.canonicalLabelling.baseLabel) := inferInstance
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding g
  obtain ⟨c,hc⟩ := component_embeds_binary (X := hB.canonicalLabelling.baseBlock) hf
    (inducedGroup (stabilizer U hB.canonicalLabelling.baseBlock) hB.canonicalLabelling.baseBlock)
  have htop (k : π.ker) : (ρ k.val).right = 1 := MonoidHom.mem_ker.mp k.property
  let r : π.ker →* FourPairSigns := {
    toFun := fun k i => c ((ρ k.val).left (e.symm i))
    map_one' := by funext i; change c ((ρ 1).left _) = 1; rw [map_one]; exact map_one c
    map_mul' := fun k l => by
      funext i
      change c ((ρ (k.val*l.val)).left _) = _
      rw [map_mul,mul_left_apply,htop,inv_one,one_smul]
      exact map_mul c _ _ }
  refine ⟨r,?_,?_⟩
  · intro a b hab
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective g
    apply SemidirectProduct.ext _ ((htop a).trans (htop b).symm)
    funext i
    apply hc
    have hh := congrFun hab (e i)
    change c ((ρ a.val).left (e.symm (e i))) = c ((ρ b.val).left (e.symm (e i))) at hh
    simpa only [e.symm_apply_apply] using hh
  · intro p hp
    obtain ⟨t,ht⟩ := MonoidHom.mem_range.mp
      (ha ((alternatingGroup (Fin 4)).inv_mem (Equiv.Perm.mem_alternatingGroup.mpr hp)))
    obtain ⟨a,hatop⟩ := toInducedGroup_surjective t
    change (ρ a).right = t at hatop
    refine ⟨a,fun k => ?_⟩
    funext i
    have hg : (ρ a).right⁻¹ • e.symm i = e.symm (p i) := by
      apply e.injective
      rw [hatop,e.apply_symm_apply]
      have h := congrArg (fun q : Perm (Fin 4) => q⁻¹) ht
      change (e.permCongrHom (t : Perm (blockSystem U B)))⁻¹ = (p⁻¹)⁻¹ at h
      rw [← map_inv,inv_inv] at h
      exact DFunLike.congr_fun h i
    change c ((ρ (a*k.val*a⁻¹)).left (e.symm i)) = c ((ρ k.val).left (e.symm (p i)))
    simp only [map_mul,map_inv,mul_left_apply,SemidirectProduct.mul_right,inv_left_apply,
      htop,mul_one,smul_inv_smul]
    rw [hg,mul_comm (c ((ρ a).left (e.symm i))),mul_inv_cancel_right]

/-- A single binary character and its conjugates separate every normal
section of the physical flip kernel. -/
theorem four_pair_kernel_character_comparison (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B)
    (hf : Nat.card B = 2) (e : blockSystem U B ≃ Fin 4)
    (ha : alternatingGroup (Fin 4) ≤ numberedGroup (inducedGroup U (blockSystem U B)) e) :
    ∃ (P : Subgroup (Perm (Fin 4))) (A : ℕ), ∀ (b M : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M) →
      Nat.card (OrbitQuotientMap J U) ≤ A*M*Nat.card (OrbitQuotientMap J P) := by
  let π := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict
  let T := (MulAction.toPermHom U (blockSystem U B)).range
  have hπ := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict_surjective
  let f := numberedPermHom T e
  let E := MonoidHom.ofInjective (numberedPermHom_injective (G := T) (e := e))
  obtain ⟨r,hr,hact⟩ := four_pair_flip_code U hB hf e ha
  let : IsMulCommutative π.ker := IsMulCommutative.of_comm (fun a b =>
    hr (by rw [map_mul,map_mul,mul_comm]))
  have hsep : OrbitFibre.SeparatesKernelQuotients π C 1 := by
    intro I
    let S := I.val.map r
    have hS (v : FourPairSigns) (hv : v ∈ S) (p : Perm (Fin 4)) (hp : p.sign = 1) :
        v ∘ p ∈ S := by
      obtain ⟨k,hk,rfl⟩ := hv
      obtain ⟨a,ha⟩ := hact p hp
      exact ha k ▸ Subgroup.mem_map_of_mem r (I.property a k hk)
    obtain ⟨χ,hχ,hsep⟩ := FourPairSigns.exists_character_cutting_out S hS
    refine ⟨fun _ => χ.comp r,fun _ k hk => hχ (Subgroup.mem_map_of_mem r hk),fun k hk => ?_⟩
    have hm := hsep (r k) (fun p hp => by
      obtain ⟨a,ha⟩ := hact p hp
      rw [← ha]
      exact hk a 0)
    obtain ⟨z,hz,he⟩ := hm
    exact hr he ▸ hz
  refine ⟨f.range,Nat.card (OrbitFibre.InvariantKernelSubgroups π)*Nat.card π.ker^Group.rank T,?_⟩
  intro b M J hM
  have hh := quotient_maps_le_of_exterior_character_bound π hπ J hsep (M := M) (fun t =>
    hM _ (exteriorKernel_index_le t).1 ((exteriorKernel_index_le t).2.trans
      (Nat.card_le_card_of_surjective _ hπ)))
  rw [orbit_quotient_maps_congr J E] at hh
  simpa only [pow_one] using hh

end Erdos1162
