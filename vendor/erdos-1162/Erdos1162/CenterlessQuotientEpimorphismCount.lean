module

public import Erdos1162.CenterlessEpimorphismCount
public import Erdos1162.CenterlessKernelLifting
import all Erdos1162.CenterlessEpimorphismCount

/-!
# Epimorphisms through a quotient with centerless kernel

For a surjection `π : U → Q` with centerless kernel, an epimorphism `J → U` lifting a fixed
`ψ : J → Q` maps `ker ψ` onto `ker π` (`kernelRestriction_surjective`), and its restriction to
`[ker ψ, ker ψ]` determines its kernel (`ker_eq_of_commutatorRestriction_eq`).
`card_lifts_le_commutator_signatures` bounds the lifts of one top map by the number of signatures
times `|Aut U|`, and `card_epimorphisms_le_quotient_commutator_signatures` gives
`|Epi J U| ≤ |Epi J Q| · M · |Aut U|` from a uniform signature budget `M`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162.CenterlessQuotientEpimorphisms

variable {J U Q : Type*} [Group J] [Group U] [Group Q]

/-- An onto homomorphism between the indicated groups. -/
abbrev Epi (J U : Type*) [Group J] [Group U] :=
  {f : J →* U // Function.Surjective f}

/-- An onto homomorphism inducing the given map to the top quotient. -/
abbrev Lift (π : U →* Q) (ψ : J →* Q) :=
  {f : Epi J U // π.comp f.val = ψ}

/-- Restrict an onto lift to the kernel of the prescribed top map. -/
def kernelRestriction (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) : ψ.ker →* π.ker :=
  (f.val.val.comp ψ.ker.subtype).codRestrict π.ker (fun x => by
    apply MonoidHom.mem_ker.mpr
    change π (f.val.val x.val) = 1
    have hx := DFunLike.congr_fun f.property x.val
    exact hx.trans (MonoidHom.mem_ker.mp x.property))

theorem kernelRestriction_surjective (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    Function.Surjective (kernelRestriction π ψ f) := by
  intro a
  obtain ⟨x,hx⟩ := f.val.property a.val
  have h := DFunLike.congr_fun f.property x
  change π (f.val.val x) = ψ x at h
  rw [hx,MonoidHom.mem_ker.mp a.property] at h
  exact ⟨⟨x,MonoidHom.mem_ker.mpr h.symm⟩,Subtype.ext hx⟩

/-- Record only the commutator part of the kernel restriction. -/
def commutatorRestriction (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    commutator ψ.ker →* π.ker :=
  (kernelRestriction π ψ f).comp (commutator ψ.ker).subtype

private theorem map_kernelRestriction_ker (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    (kernelRestriction π ψ f).ker.map ψ.ker.subtype = f.val.val.ker := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hy))
  · intro hx
    have h := DFunLike.congr_fun f.property x
    change π (f.val.val x) = ψ x at h
    rw [MonoidHom.mem_ker.mp hx,map_one] at h
    let y : ψ.ker := ⟨x,MonoidHom.mem_ker.mpr h.symm⟩
    exact ⟨y,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx)),rfl⟩

/-- On a fixed top fibre, the commutator restriction determines the
full kernel when the target kernel is centerless. -/
theorem ker_eq_of_commutatorRestriction_eq (π : U →* Q) (ψ : J →* Q)
    (hcenter : ∀ a : π.ker, (∀ b : π.ker, Commute a b) → a = 1)
    {f g : Lift π ψ} (h : commutatorRestriction π ψ f = commutatorRestriction π ψ g) :
    f.val.val.ker = g.val.val.ker := by
  let a := kernelRestriction π ψ f
  let b := kernelRestriction π ψ g
  have hD (x : ψ.ker) (hx : x ∈ commutator ψ.ker) : a x = b x :=
    DFunLike.congr_fun h (⟨x,hx⟩ : commutator ψ.ker)
  have he : a.ker = b.ker :=
    le_antisymm
      (ker_le_of_eq_on_commutator hcenter a b (kernelRestriction_surjective π ψ g) hD)
      (ker_le_of_eq_on_commutator hcenter b a (kernelRestriction_surjective π ψ f)
        (fun x hx => (hD x hx).symm))
  rw [← map_kernelRestriction_ker π ψ f, ← map_kernelRestriction_ker π ψ g]
  exact congrArg (Subgroup.map ψ.ker.subtype) he

local instance finiteMonoidHoms {G T : Type*} [Group G] [Group T] [Finite G] [Finite T] :
    Finite (G →* T) :=
  Finite.of_injective (fun f : G →* T => (f : G → T)) DFunLike.coe_injective

/-- The number of lifts of one top map is bounded by the number of
signatures times the order of the target automorphism group. -/
theorem card_lifts_le_commutator_signatures [Finite J] [Finite U]
    (π : U →* Q) (ψ : J →* Q)
    (hcenter : ∀ a : π.ker, (∀ b : π.ker, Commute a b) → a = 1)
    {L : Type*} [Finite L] (signature : Lift π ψ → L)
    (hsep : ∀ f g, signature f = signature g →
      commutatorRestriction π ψ f = commutatorRestriction π ψ g) :
    Nat.card (Lift π ψ) ≤ Nat.card L * Nat.card (MulAut U) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hbound (l : L) : Nat.card {f // signature f = l} ≤ Nat.card (MulAut U) := by
    let S := {f // signature f = l}
    by_cases hs : Nonempty S
    · obtain ⟨f⟩ := hs
      let T := {g : Epi J U // g.val.ker = f.val.val.val.ker}
      let encode (g : S) : T :=
        ⟨g.val.val,ker_eq_of_commutatorRestriction_eq π ψ hcenter
          (hsep g.val f.val (g.property.trans f.property.symm))⟩
      apply (Nat.card_le_card_of_injective encode ?_).trans_eq
        (card_kernelClass f.val.val)
      intro g z hz
      exact Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) hz))
    · let : IsEmpty S := ⟨fun f => hs ⟨f⟩⟩
      change Nat.card S ≤ _
      simp
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv signature),Nat.card_sigma]
  apply (Finset.sum_le_sum (fun l _ => hbound l)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  rfl

/-- A uniform signature budget for the commutator restrictions over each
onto top map bounds all epimorphisms to the full target. -/
theorem card_epimorphisms_le_quotient_commutator_signatures
    [Finite J] [Finite U] [Finite Q]
    (π : U →* Q) (hπ : Function.Surjective π)
    (hcenter : ∀ a : π.ker, (∀ b : π.ker, Commute a b) → a = 1) (M : ℕ)
    (hsign : ∀ ψ : Epi J Q, ∃ (L : Type) (_ : Finite L) (signature : Lift π ψ.val → L),
      Nat.card L ≤ M ∧ (∀ f g, signature f = signature g →
        commutatorRestriction π ψ.val f = commutatorRestriction π ψ.val g)) :
    Nat.card (Epi J U) ≤ Nat.card (Epi J Q) * M * Nat.card (MulAut U) := by
  classical
  let top (f : Epi J U) : Epi J Q := ⟨π.comp f.val,hπ.comp f.property⟩
  let : Fintype (Epi J Q) := Fintype.ofFinite _
  have hbound (ψ : Epi J Q) : Nat.card {f // top f = ψ} ≤ M * Nat.card (MulAut U) := by
    obtain ⟨L,hL,signature,hcard,hsep⟩ := hsign ψ
    let : Finite L := hL
    let encode (f : {f // top f = ψ}) : Lift π ψ.val :=
      ⟨f.val,congrArg (fun g : Epi J Q => g.val) f.property⟩
    refine (Nat.card_le_card_of_injective encode ?_).trans
      ((card_lifts_le_commutator_signatures π ψ.val hcenter signature hsep).trans
        (Nat.mul_le_mul_right _ hcard))
    intro f g h
    exact Subtype.ext (congrArg (fun z : Lift π ψ.val => z.val) h)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv top),Nat.card_sigma]
  apply (Finset.sum_le_sum (fun ψ _ => hbound ψ)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_assoc]
  rfl

/-- info: 'Erdos1162.CenterlessQuotientEpimorphisms.card_epimorphisms_le_quotient_commutator_signatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_epimorphisms_le_quotient_commutator_signatures

end Erdos1162.CenterlessQuotientEpimorphisms
