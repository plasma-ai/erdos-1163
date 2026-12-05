module

public import Erdos1162.PrimeCharacterBound
public import Mathlib.GroupTheory.Solvable
import Erdos1162.CenterlessKernelLifting

/-!
# Epimorphism counts through a minimal self-centralizing derived term

A minimal self-centralizing normal subgroup `E` lies in every nontrivial normal subgroup of `U` and
is a derived term when `U` is solvable. If `E = derivedSeries U k`, epimorphisms `G → U` whose
kernels agree on `derivedSeries G k` have equal kernels, and a nontrivial character of `E` bounds
their count by the corresponding character count on `derivedSeries G k` times `|Aut U|`. For finite
`U` and prime `p`, a nontrivial `ZMod p` character of this term bounds epimorphisms `J → U` from
`J ≤ S_b` by `|Aut U|·p^{⌊b/p⌋}`.
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- Every nontrivial normal subgroup contains a minimal self-centralizing
normal subgroup. -/
theorem minimal_self_centralizing_le_nontrivial_normal {U : Type*} [Group U]
    (E : Subgroup U) [E.Normal]
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : E ≤ N := by
  let := hN
  obtain hbot | he := hmin (N ⊓ E) inferInstance inf_le_right
  · have hc : ⁅N,E⁆ = ⊥ := le_bot_iff.mp ((Subgroup.commutator_le_inf _ _).trans hbot.le)
    have hNE := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans hself
    exact (hne ((inf_of_le_left hNE).symm.trans hbot)).elim
  · exact he ▸ inf_le_left

/-- The final nontrivial derived term of a solvable group is its minimal
self-centralizing normal subgroup. -/
theorem solvable_last_derived_eq_minimal_self_centralizing {U : Type*} [Group U] [Group.IsSolvable U]
    (E : Subgroup U) [E.Normal] (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E) :
    ∃ k : ℕ, derivedSeries U k = E := by
  classical
  have hsol : ∃ n : ℕ, derivedSeries U n = ⊥ := Group.IsSolvable.solvable
  have hz := Nat.find_spec hsol
  have hpos : Nat.find hsol ≠ 0 := by
    intro hz0
    rw [hz0,derivedSeries_zero] at hz
    exact hE (le_bot_iff.mp (le_top.trans hz.le))
  let k := Nat.find hsol-1
  have hk : k+1 = Nat.find hsol := by dsimp [k]; omega
  have hne : derivedSeries U k ≠ ⊥ := Nat.find_min hsol (by omega)
  have hab : ⁅derivedSeries U k,derivedSeries U k⁆ = ⊥ := by
    rw [← derivedSeries_succ,hk]
    exact hz
  have hED := minimal_self_centralizing_le_nontrivial_normal E hmin hself _ (derivedSeries_normal U k) hne
  exact ⟨k,le_antisymm ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hab).trans
    ((Subgroup.centralizer_le hED).trans hself)) hED⟩

section KernelRecovery

variable {G U : Type*} [Group G] [Group U]
  {E : Subgroup U} {k : ℕ}

private theorem epi_ker_le_of_inter_derivedSeries_le
    (hD : derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (f g : G →* U) (hg : Function.Surjective g)
    (h : f.ker ⊓ derivedSeries G k ≤ g.ker) : f.ker ≤ g.ker := by
  let S (i : ℕ) := f.ker ⊓ derivedSeries G i
  let T (i : ℕ) := (S i).map g
  have hzero : T k = ⊥ := (Subgroup.map_eq_bot_iff _).mpr h
  have hdown (i : ℕ) (hi : i < k) (hz : T (i+1) = ⊥) : T i = ⊥ := by
    have hle : ⁅S i,derivedSeries G i⁆ ≤ S (i+1) :=
      le_inf ((Subgroup.commutator_le_left _ _).trans inf_le_left)
        (Subgroup.commutator_mono inf_le_right le_rfl)
    have hc : ⁅T i,derivedSeries U i⁆ = ⊥ := by
      rw [show T i = (S i).map g from rfl,← map_derivedSeries_eq hg i,← Subgroup.map_commutator]
      exact le_bot_iff.mp ((Subgroup.map_mono hle).trans hz.le)
    have hEi : E ≤ derivedSeries U i := hD ▸ derivedSeries_antitone U hi.le
    have hTE : T i ≤ E := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans
      ((Subgroup.centralizer_le hEi).trans hself)
    have hS : (S i).Normal := inferInstanceAs (f.ker ⊓ derivedSeries G i).Normal
    obtain hbot | he := hmin (T i) (hS.map g hg) hTE
    · exact hbot
    · have hc' : ⁅derivedSeries U i,E⁆ = ⊥ := by
        rw [Subgroup.commutator_comm,← he]
        exact hc
      have hIE := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc').trans hself
      have hd : derivedSeries U (i+1) = ⊥ := by
        rw [derivedSeries_succ]
        exact le_bot_iff.mp ((Subgroup.commutator_mono le_rfl hIE).trans hc'.le)
      have hle : E ≤ derivedSeries U (i+1) := hD ▸ derivedSeries_antitone U hi
      exact (hE (le_bot_iff.mp (hle.trans hd.le))).elim
  have hback : ∀ d i : ℕ, i+d = k → T i = ⊥ := by
    intro d
    induction d with
    | zero =>
        intro i hi
        have he : i = k := by simpa only [Nat.add_zero] using hi
        exact he.symm ▸ hzero
    | succ d ih =>
        intro i hi
        exact hdown i (by omega) (ih (i+1) (by omega))
  have ht : (f.ker ⊓ derivedSeries G 0).map g = ⊥ := hback k 0 (zero_add k)
  rw [derivedSeries_zero,inf_top_eq] at ht
  exact (Subgroup.map_eq_bot_iff _).mp ht

/-- The intersection with the source's derived subgroup determines the full
kernel when the corresponding target term is minimal and self-centralizing. -/
theorem epi_ker_eq_of_inter_derivedSeries_eq
    (hD : derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (f g : G →* U) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker ⊓ derivedSeries G k = g.ker ⊓ derivedSeries G k) : f.ker = g.ker :=
  le_antisymm (epi_ker_le_of_inter_derivedSeries_le hD hE hmin hself f g hg (h.le.trans inf_le_left))
    (epi_ker_le_of_inter_derivedSeries_le hD hE hmin hself g f hf (h.ge.trans inf_le_left))

private def derivedRestriction (hD : derivedSeries U k = E) (f : G →* U) (hf : Function.Surjective f) :
    derivedSeries G k →* E :=
  (f.comp (derivedSeries G k).subtype).codRestrict E (fun x => by
    rw [← hD,← map_derivedSeries_eq hf k]
    exact Subgroup.mem_map_of_mem f x.property)

private theorem derived_character_normalCore_eq {C : Type*} [Group C]
    (hD : derivedSeries U k = E)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (f : G →* U) (hf : Function.Surjective f)
    (χ : E →* C) (hχ : ∃ z : E, χ z ≠ 1) :
    ((χ.comp (derivedRestriction hD f hf)).ker.map (derivedSeries G k).subtype).normalCore =
      f.ker ⊓ derivedSeries G k := by
  let q := χ.comp (derivedRestriction hD f hf)
  let Q := q.ker.map (derivedSeries G k).subtype
  have hQD : Q ≤ derivedSeries G k := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hcD := Q.normalCore_le.trans hQD
  have hCE : Q.normalCore.map f ≤ E :=
    (Subgroup.map_mono hcD).trans_eq ((map_derivedSeries_eq hf k).trans hD)
  have hnormal : (Q.normalCore.map f).Normal :=
    (inferInstance : Q.normalCore.Normal).map f hf
  have hbot : Q.normalCore.map f = ⊥ := by
    apply (hmin _ hnormal hCE).resolve_right
    intro he
    obtain ⟨z,hz⟩ := hχ
    have hzm : z.val ∈ Q.normalCore.map f := he.symm ▸ z.property
    obtain ⟨a,ha,hea⟩ := hzm
    obtain ⟨y,hy,hey⟩ := Q.normalCore_le ha
    have hzy : derivedRestriction hD f hf y = z := Subtype.ext (by
      change f y.val = z.val
      rw [show y.val = a from hey,hea])
    apply hz
    have hy' := MonoidHom.mem_ker.mp hy
    change χ (derivedRestriction hD f hf y) = 1 at hy'
    simpa only [hzy] using hy'
  apply le_antisymm (le_inf ((Subgroup.map_eq_bot_iff _).mp hbot) hcD)
  apply Subgroup.normal_le_normalCore.mpr
  intro x hx
  refine ⟨⟨x,hx.2⟩,?_,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change χ (derivedRestriction hD f hf ⟨x,hx.2⟩) = 1
  rw [← map_one χ]
  exact congrArg χ (Subtype.ext (MonoidHom.mem_ker.mp hx.1))

end KernelRecovery

/-- A nontrivial character on the minimal self-centralizing derived term
records the kernel of an epimorphism. Its remaining choices are automorphisms. -/
theorem card_epimorphisms_le_minimal_derived_characters {G U C : Type*}
    [Group G] [Group U] [Group C] [Finite G] [Finite U] [Finite C]
    {E : Subgroup U} {k : ℕ} (hD : derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (χ : E →* C) (hχ : ∃ z : E, χ z ≠ 1) :
    Nat.card {f : G →* U // Function.Surjective f} ≤
      Nat.card (derivedSeries G k →* C) * Nat.card (U ≃* U) := by
  classical
  let F := {f : G →* U // Function.Surjective f}
  let D := derivedSeries G k
  let : Finite (D →* C) := Finite.of_injective (fun f : D →* C => (f : D → C)) DFunLike.coe_injective
  let restrict (f : F) : D →* C := χ.comp (derivedRestriction hD f.val f.property)
  have hker {f g : F} (h : restrict f = restrict g) : f.val.ker = g.val.ker := by
    apply epi_ker_eq_of_inter_derivedSeries_eq hD hE hmin hself f.val g.val f.property g.property
    rw [← derived_character_normalCore_eq hD hmin f.val f.property χ hχ,
      ← derived_character_normalCore_eq hD hmin g.val g.property χ hχ]
    change ((restrict f).ker.map D.subtype).normalCore = ((restrict g).ker.map D.subtype).normalCore
    rw [h]
  exact card_surjective_le_card_mul_card_mulAut restrict (fun _ _ he => hker he)

/-- The full epimorphism term pays one prime character on a literal subgroup
of the same exterior permutation group. -/
theorem minimal_derived_epimorphisms_le_prime_characters {U : Type*} [Group U] [Finite U]
    {E : Subgroup U} {k p b : ℕ} (hp : p.Prime) (J : Subgroup (Perm (Fin b)))
    (hD : derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (χ : E →* Multiplicative (ZMod p)) (hχ : ∃ z : E, χ z ≠ 1) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*p^(b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  let D := derivedSeries J k
  let V := D.map J.subtype
  let e := D.equivMapOfInjective J.subtype J.subtype_injective
  have hchar : Nat.card (D →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
    rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
    exact permutation_prime_character_card_le hp V
  rw [mul_comm]
  exact (card_epimorphisms_le_minimal_derived_characters hD hE hmin hself χ hχ).trans
    (Nat.mul_le_mul_right _ hchar)

/-- The prime character bound for a solvable group with a minimal
self-centralizing normal subgroup, using its actual terminal derived term. -/
theorem solvable_minimal_self_centralizing_epimorphisms_le_prime_characters
    {U : Type*} [Group U] [Finite U] [Group.IsSolvable U]
    (E : Subgroup U) [E.Normal] (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    {p b : ℕ} (hp : p.Prime) (J : Subgroup (Perm (Fin b)))
    (χ : E →* Multiplicative (ZMod p)) (hχ : ∃ z : E, χ z ≠ 1) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*p^(b/p) := by
  obtain ⟨k,hD⟩ := solvable_last_derived_eq_minimal_self_centralizing E hE hmin hself
  exact minimal_derived_epimorphisms_le_prime_characters hp J hD hE hmin hself χ hχ

/-- info: 'Erdos1162.solvable_minimal_self_centralizing_epimorphisms_le_prime_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solvable_minimal_self_centralizing_epimorphisms_le_prime_characters

end Erdos1162
