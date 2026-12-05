module

public import Erdos1162.AffineComparatorKernel
public import Erdos1162.PrimeCharacterBound
import Erdos1162.CenterlessKernelLifting

/-!
# Epimorphism counts from a prime character on the socle

Let `V` be a nontrivial normal subgroup of a finite group `U`, contained in every nontrivial normal
subgroup and containing its own centralizer in `U`. If `V` has a nontrivial character to `ZMod p`
for a prime `p`, `affine_fixed_source_epimorphisms_le_prime_characters` bounds the number of
epimorphisms from any `J ≤ S_b` onto `U` by `|Aut U| · p^⌊b/p⌋`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

variable {G U : Type} [Group G] [Group U] {E : Subgroup U}

private def affineRestriction (F : Subgroup G)
    (hF : ∀ (f : G →* U), Function.Surjective f → F.map f = E)
    (f : G →* U) (hf : Function.Surjective f) : F →* E :=
  (f.comp F.subtype).codRestrict E (fun x => by
    rw [← hF f hf]
    exact Subgroup.mem_map_of_mem f x.property)

private theorem affine_character_normalCore_eq {C : Type*} [Group C]
    (F : Subgroup G) [F.Normal] (hF : ∀ (f : G →* U), Function.Surjective f → F.map f = E)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (f : G →* U) (hf : Function.Surjective f)
    (χ : E →* C) (hχ : ∃ z : E, χ z ≠ 1) :
    ((χ.comp (affineRestriction F hF f hf)).ker.map F.subtype).normalCore =
      f.ker ⊓ F := by
  let q := χ.comp (affineRestriction F hF f hf)
  let Q := q.ker.map F.subtype
  have hQD : Q ≤ F := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hcD := Q.normalCore_le.trans hQD
  have hCE : Q.normalCore.map f ≤ E :=
    (Subgroup.map_mono hcD).trans_eq (hF f hf)
  have hnormal : (Q.normalCore.map f).Normal :=
    (inferInstance : Q.normalCore.Normal).map f hf
  have hbot : Q.normalCore.map f = ⊥ := by
    apply (hmin _ hnormal hCE).resolve_right
    intro he
    obtain ⟨z,hz⟩ := hχ
    have hzm : z.val ∈ Q.normalCore.map f := he.symm ▸ z.property
    obtain ⟨a,ha,hea⟩ := hzm
    obtain ⟨y,hy,hey⟩ := Q.normalCore_le ha
    have hzy : affineRestriction F hF f hf y = z := Subtype.ext (by
      change f y.val = z.val
      rw [show y.val = a from hey,hea])
    apply hz
    have hy' := MonoidHom.mem_ker.mp hy
    change χ (affineRestriction F hF f hf y) = 1 at hy'
    simpa only [hzy] using hy'
  apply le_antisymm (le_inf ((Subgroup.map_eq_bot_iff _).mp hbot) hcD)
  apply Subgroup.normal_le_normalCore.mpr
  intro x hx
  refine ⟨⟨x,hx.2⟩,?_,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change χ (affineRestriction F hF f hf ⟨x,hx.2⟩) = 1
  rw [← map_one χ]
  exact congrArg χ (Subtype.ext (MonoidHom.mem_ker.mp hx.1))

/-- One character on the common kernel of the exterior maps to the smaller
quotient determines a full epimorphism up to an automorphism of its target. -/
theorem affine_fixed_source_epimorphisms_le_prime_characters {U : Type} [Group U] [Finite U]
    (V : Subgroup U) [V.Normal] (hV : V ≠ ⊥)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → V ≤ N)
    (hcent : Subgroup.centralizer (V : Set U) ≤ V)
    {p b : ℕ} (hp : p.Prime) (J : Subgroup (Perm (Fin b)))
    (χ : V →* Multiplicative (ZMod p)) (hχ : ∃ z : V, χ z ≠ 1) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*p^(b/p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let R := U ⧸ V
  let π := QuotientGroup.mk' V
  have hsmall : Nat.card R < Nat.card U := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup V]
    exact lt_mul_of_one_lt_right Nat.card_pos (V.one_lt_card_iff_ne_bot.mpr hV)
  let F := affineComparatorKernel J R
  let : F.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  have himg (f : J →* U) (hf : Function.Surjective f) : F.map f = V := by
    have htop : V ≤ (⊤ : Subgroup J).map f := by rw [Subgroup.map_top_of_surjective _ hf]; exact le_top
    simpa only [top_inf_eq] using affineComparatorKernel_map_inf V hV hmin hcent π
      (QuotientGroup.ker_mk' _) hsmall f hf ⊤ htop
  have hmin' (S : Subgroup U) (hS : S.Normal) (hSV : S ≤ V) : S = ⊥ ∨ S = V := by
    by_cases hs : S = ⊥
    · exact Or.inl hs
    · exact Or.inr (le_antisymm hSV (hmin S hS hs))
  let Src := {f : J →* U // Function.Surjective f}
  let label (f : Src) := χ.comp (affineRestriction F himg f.val f.property)
  have hle {f g : Src} (h : label f = label g) : f.val.ker ≤ g.val.ker := by
    have hinter : f.val.ker ⊓ F = g.val.ker ⊓ F := by
      rw [← affine_character_normalCore_eq F himg hmin' f.val f.property χ hχ,
        ← affine_character_normalCore_eq F himg hmin' g.val g.property χ hχ]
      exact congrArg (fun a : F →* Multiplicative (ZMod p) => (a.ker.map F.subtype).normalCore) h
    by_contra hnot
    have hne : f.val.ker.map g.val ≠ ⊥ := fun hb => hnot ((Subgroup.map_eq_bot_iff _).mp hb)
    have hmeet := affineComparatorKernel_map_inf V hV hmin hcent π (QuotientGroup.ker_mk' _)
      hsmall g.val g.property f.val.ker (hmin _ (f.val.normal_ker.map _ g.property) hne)
    apply hV
    rw [← hmeet]
    exact (Subgroup.map_eq_bot_iff _).mpr (hinter.le.trans inf_le_left)
  let : Finite (F →* Multiplicative (ZMod p)) := Finite.of_injective
    (fun f : F →* Multiplicative (ZMod p) => (f : F → Multiplicative (ZMod p))) DFunLike.coe_injective
  have hcount := card_surjective_le_card_mul_card_mulAut label
    (fun _ _ he => le_antisymm (hle he) (hle he.symm))
  let e := F.equivMapOfInjective J.subtype J.subtype_injective
  have hchar : Nat.card (F →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
    rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
    exact permutation_prime_character_card_le hp (F.map J.subtype)
  rw [mul_comm]
  exact hcount.trans (Nat.mul_le_mul_right _ hchar)

end Erdos1162

/-- info: 'Erdos1162.affine_fixed_source_epimorphisms_le_prime_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.affine_fixed_source_epimorphisms_le_prime_characters
