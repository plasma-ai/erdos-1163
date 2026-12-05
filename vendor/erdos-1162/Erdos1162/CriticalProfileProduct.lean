module

public import Erdos1162.RealizedRemainder
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.SetLike.Fintype

/-!
# Critical profile products and their noncanonical subgroups

`HasRealizedCriticalProfile n H` means that `H` is the labelled realization of a subgroup projecting
onto each factor of a critical profile product. When such a subgroup contains the kernel of
`profileProductQuotient`, `profileProductRealization_eq_canonical_of_kernel_le` identifies its
realization with that of a full configuration. `card_realized_critical_outside_le` bounds the number
of realized critical subgroups outside the configuration embedding by the number of choices of
profile, layout and full-projection subgroup omitting part of the kernel.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- The product of the local permutation groups at the actual profile blocks. -/
abbrev ProfileActionProduct {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :=
  (i : ProfileBlock ε p.val) → (profileBlock i.1).group

/-- The product map to the binary quotient on each block. -/
noncomputable def profileProductQuotient {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :
    ProfileActionProduct p →*
      ((i : ProfileBlock ε p.val) → Multiplicative (Fin (profileOrbitRank i.1) → ZMod 2)) :=
  blockMap (fun i : ProfileBlock ε p.val => (profileBlock i.1).quotient)

/-- Realize a subgroup of the literal product on its labelled block layout. -/
noncomputable def profileProductRealization {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (l : ProfileLayout ε p.val) (J : Subgroup (ProfileActionProduct p)) :
    Subgroup (Perm (Fin (2*R+ε.toNat))) :=
  J.map ((labelledPermHom (profilePointLabel p l)).comp
    (blockMap (fun i : ProfileBlock ε p.val => (profileBlock i.1).group.subtype)))

/-- Full block projections mean that the actual local permutations include
every element of each listed block group. -/
def HasFullProfileProductProjections {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (J : Subgroup (ProfileActionProduct p)) : Prop :=
  ∀ i : ProfileBlock ε p.val, Function.Surjective (fun x : J => x.val i)

/-- The actual labelled subgroup has the indicated full local projections
on the groups of a native critical profile. -/
def HasRealizedCriticalProfile (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (p : ↥(profileFiber (n/2) (decide (n%2=1)))) (l : ProfileLayout (decide (n%2=1)) p.val)
    (J : Subgroup (ProfileActionProduct p)), HasFullProfileProductProjections p J ∧
      subgroupDegreeEquiv (degree_from_rank_parity n) (profileProductRealization p l J) = H

/-- The binary subspace model exhausts the subgroups of the product of
binary quotients. -/
theorem configurationQuotientSubgroup_surjective {R : ℕ} {ε : Bool}
    (p : ↥(profileFiber R ε)) : Function.Surjective (configurationQuotientSubgroup p) := by
  intro T
  let q := (configurationQuotientEquiv p).toMonoidHom
  let A := AddSubgroup.toSubgroup.symm (T.comap q)
  let U := AddSubgroup.toZModSubmodule 2 A
  refine ⟨U, ?_⟩
  change U.toAddSubgroup.toSubgroup.map q = T
  have hU : U.toAddSubgroup.toSubgroup = T.comap q := by
    change (AddSubgroup.toZModSubmodule 2 A).toAddSubgroup.toSubgroup = T.comap q
    rw [AddSubgroup.toZModSubmodule_toAddSubgroup]
    exact AddSubgroup.toSubgroup.apply_symm_apply _
  rw [hU, Subgroup.map_comap_eq_self_of_surjective (configurationQuotientEquiv p).surjective]

/-- A full product subgroup retaining the product kernel is the canonical
realization of its quotient image. -/
theorem profileProductRealization_eq_canonical_of_kernel_le {R : ℕ} {ε : Bool}
    (p : ↥(profileFiber R ε)) (l : ProfileLayout ε p.val)
    (J : Subgroup (ProfileActionProduct p)) (hJ : HasFullProfileProductProjections p J)
    (hker : (profileProductQuotient p).ker ≤ J) :
    ∃ (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (_hU : ConfigurationFull (⟨p,l,U⟩ : LabelledConfiguration R ε)),
      realizeProfileConfiguration profileBlock ⟨p,l,U⟩ = profileProductRealization p l J := by
  let q := profileProductQuotient p
  obtain ⟨U,hU⟩ := configurationQuotientSubgroup_surjective p (J.map q)
  have hfull : ConfigurationFull (⟨p,l,U⟩ : LabelledConfiguration R ε) := by
    intro i
    apply (configurationQuotientSubgroup_full_iff p U i).mp
    rw [hU]
    intro v
    obtain ⟨x,hx⟩ := (profileBlock i.1).quotient_surjective v
    obtain ⟨g,hg⟩ := hJ i x
    exact ⟨⟨q g.val,⟨g.val,g.property,rfl⟩⟩, (congrArg (profileBlock i.1).quotient hg).trans hx⟩
  refine ⟨U,hfull,?_⟩
  unfold realizeProfileConfiguration realizeBlockLift profileProductRealization
  change ((configurationQuotientSubgroup p U).comap q).map _ = J.map _
  rw [hU,Subgroup.comap_map_eq_self hker]

/-- The subdirect product of a noncanonical critical group must omit some
element of the central product kernel. -/
abbrev NoncanonicalProfileProduct {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :=
  {J : Subgroup (ProfileActionProduct p) //
    HasFullProfileProductProjections p J ∧ ¬ (profileProductQuotient p).ker ≤ J}

/-- Each labelled subgroup outside the canonical embedding is counted by an
actual layout and a noncanonical full subgroup of its local product. -/
theorem card_realized_critical_outside_le (n : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin n)) //
      HasRealizedCriticalProfile n H ∧ H ∉ Set.range (configurationEmbedding n)} ≤
      Nat.card (Σ p : ↥(profileFiber (n/2) (decide (n%2=1))),
        ProfileLayout (decide (n%2=1)) p.val × NoncanonicalProfileProduct p) := by
  classical
  let A := {H : Subgroup (Perm (Fin n)) //
    HasRealizedCriticalProfile n H ∧ H ∉ Set.range (configurationEmbedding n)}
  let B := Σ p : ↥(profileFiber (n/2) (decide (n%2=1))),
    ProfileLayout (decide (n%2=1)) p.val × NoncanonicalProfileProduct p
  let realize (x : B) := subgroupDegreeEquiv (degree_from_rank_parity n)
    (profileProductRealization x.1 x.2.1 x.2.2.val)
  have hmark (H : A) : ∃ x : B, realize x = H.val := by
    obtain ⟨p,l,J,hJ,hr⟩ := H.property.1
    have hker : ¬ (profileProductQuotient p).ker ≤ J := by
      intro hk
      obtain ⟨U,hU,hphys⟩ := profileProductRealization_eq_canonical_of_kernel_le p l J hJ hk
      apply H.property.2
      refine ⟨⟨⟨p,l,U⟩,hU⟩,?_⟩
      change subgroupDegreeEquiv (degree_from_rank_parity n)
          (realizeProfileConfiguration profileBlock ⟨p,l,U⟩) = H.val
      rw [hphys]
      exact hr
    exact ⟨⟨p,l,J,hJ,hker⟩,hr⟩
  let encode (H : A) := (hmark H).choose
  exact Nat.card_le_card_of_injective encode
    (fun H K h => Subtype.ext ((hmark H).choose_spec.symm.trans
      ((congrArg realize h).trans (hmark K).choose_spec)))

end Erdos1162

/-- info: 'Erdos1162.card_realized_critical_outside_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.card_realized_critical_outside_le
