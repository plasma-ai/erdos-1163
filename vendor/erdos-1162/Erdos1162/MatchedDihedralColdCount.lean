module

public import Erdos1162.MatchedDihedral
public import Erdos1162.BinaryCharacterHotTail
import all Erdos1162.DihedralBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epimorphisms of cold exteriors onto the matched dihedral group

For a surjective binary exchange character `χ` of `J`, a homomorphism to the dihedral block above
`χ` is determined by its first-pair character on `ker χ` and its value on one element outside
`ker χ`. The number of lifts to `matchedDihedral` is at most `|matchedDihedral|` times the square of
the binary character count on `ker χ`. If `J ≤ S_b` satisfies `¬ BinaryCharacterHotExterior 2 J`,
`card_matched_dihedral_epi_le_of_cold` bounds its epimorphisms onto `matchedDihedral` by
`|matchedDihedral|·2^{(153/200)b}`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv
open scoped BigOperators

namespace Erdos1162

private abbrev Bit := Multiplicative (ZMod 2)

local instance finiteMatchedHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

local instance : DecidableEq dihedralBlock := fun g h =>
  decidable_of_iff (g.val = h.val) ⟨Subtype.ext,congrArg Subtype.val⟩

private def firstPairFlip (g : dihedralBlock) : Bit := Multiplicative.ofAdd (g.val 0).val

set_option maxRecDepth 10000 in
private theorem firstPairFlip_mul (g h : dihedralBlock)
    (hg : dihedralPairExchange g = 1) (hh : dihedralPairExchange h = 1) :
    firstPairFlip (g*h) = firstPairFlip g * firstPairFlip h := by
  revert g h
  decide +kernel

/-- The restriction to the first pair is a binary character on the kernel
of pair exchange. -/
private def firstPairCharacter : dihedralPairExchange.ker →* Bit where
  toFun g := firstPairFlip g.val
  map_one' := by decide +kernel
  map_mul' g h := firstPairFlip_mul g.val h.val g.property h.property

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- An exchanging element sends the second pair to the first. The two
first-pair flips therefore recover a permutation preserving both pairs. -/
private theorem eq_of_firstPairFlips (d g h : dihedralBlock)
    (hd : dihedralPairExchange d ≠ 1)
    (hg : dihedralPairExchange g = 1) (hh : dihedralPairExchange h = 1)
    (h₁ : firstPairFlip g = firstPairFlip h)
    (h₂ : firstPairFlip (d*g*d⁻¹) = firstPairFlip (d*h*d⁻¹)) : g = h := by
  revert d g h
  decide +kernel

private def firstPairOfLift {J : Type*} [Group J] (χ : J →* Bit)
    (f : J →* dihedralBlock) (h : dihedralPairExchange.comp f = χ) : χ.ker →* Bit :=
  firstPairCharacter.comp ((f.comp χ.ker.subtype).codRestrict dihedralPairExchange.ker
    (fun k => (DFunLike.congr_fun h k.val).trans k.property))

/-- Above a fixed exchange character, the first-pair character and one
exchanging lift determine the entire homomorphism to the dihedral block. -/
private theorem dihedral_lift_eq {J : Type*} [Group J] (χ : J →* Bit)
    (f g : J →* dihedralBlock) (hf : dihedralPairExchange.comp f = χ)
    (hg : dihedralPairExchange.comp g = χ) (t : J) (ht : χ t ≠ 1)
    (htEq : f t = g t) (hpair : firstPairOfLift χ f hf = firstPairOfLift χ g hg) : f = g := by
  have hflip (k : χ.ker) : firstPairFlip (f k.val) = firstPairFlip (g k.val) :=
    DFunLike.congr_fun hpair k
  have hker (k : χ.ker) : f k.val = g k.val := by
    have hd : dihedralPairExchange (f t) ≠ 1 := fun he =>
      ht ((DFunLike.congr_fun hf t).symm.trans he)
    apply eq_of_firstPairFlips (f t) (f k.val) (g k.val) hd
      ((DFunLike.congr_fun hf k.val).trans k.property)
      ((DFunLike.congr_fun hg k.val).trans k.property) (hflip k)
    have hk := hflip (MulAut.conjNormal t k)
    change firstPairFlip (f (t*k.val*t⁻¹)) = firstPairFlip (g (t*k.val*t⁻¹)) at hk
    simpa only [map_mul,map_inv,← htEq] using hk
  apply MonoidHom.ext
  intro x
  by_cases hx : χ x = 1
  · exact hker ⟨x,hx⟩
  have hbit : ∀ a b : Bit, a ≠ 1 → b ≠ 1 → a = b := by decide +kernel
  let k : χ.ker := ⟨t⁻¹*x,by
    change χ (t⁻¹*x) = 1
    rw [map_mul,map_inv,hbit (χ x) (χ t) hx ht,inv_mul_cancel]⟩
  have hkx : t*k.val = x := by simp [k]
  calc
    f x = f t * f k.val := by rw [← f.map_mul,hkx]
    _ = g t * g k.val := congrArg₂ (· * ·) htEq (hker k)
    _ = g x := by rw [← g.map_mul,hkx]

private def matchedFirst : matchedDihedral →* dihedralBlock :=
  (MonoidHom.fst _ _).comp matchedDihedral.subtype

private def matchedSecond : matchedDihedral →* dihedralBlock :=
  (MonoidHom.snd _ _).comp matchedDihedral.subtype

/-- The common exchange character on the two original dihedral factors. -/
private def matchedDihedralExchange : matchedDihedral →* Bit := dihedralPairExchange.comp matchedFirst

private theorem matchedDihedralExchange_surjective : Function.Surjective matchedDihedralExchange :=
  dihedralPairExchange_surjective.comp matchedDihedral_fst_surjective

private theorem matched_second_exchange (q : matchedDihedral) :
    dihedralPairExchange (matchedSecond q) = matchedDihedralExchange q :=
  ((mem_matchedDihedral q.val).mp q.property).symm

private abbrev ExchangeFibre {J : Type*} [Group J] (χ : J →* Bit) :=
  {f : J →* matchedDihedral // matchedDihedralExchange.comp f = χ}

/-- Both first-pair characters live on the same index-two subgroup of the
exterior, and the value of a single exchanging lift is a fixed finite label. -/
private theorem card_matched_dihedral_exchange_fibre_le {J : Type*} [Group J] [Finite J]
    (χ : J →* Bit) (hχ : Function.Surjective χ) :
    Nat.card (ExchangeFibre χ) ≤ Nat.card matchedDihedral * Nat.card (χ.ker →* Bit)^2 := by
  let c : Bit := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨t,ht⟩ := hχ c
  have hne : χ t ≠ 1 := ht.trans_ne (by decide)
  let first (f : ExchangeFibre χ) := matchedFirst.comp f.val
  let second (f : ExchangeFibre χ) := matchedSecond.comp f.val
  have hfirst (f : ExchangeFibre χ) : dihedralPairExchange.comp (first f) = χ := f.property
  have hsecond (f : ExchangeFibre χ) : dihedralPairExchange.comp (second f) = χ := by
    apply MonoidHom.ext
    intro x
    exact (matched_second_exchange (f.val x)).trans (DFunLike.congr_fun f.property x)
  let code (f : ExchangeFibre χ) : matchedDihedral × ((χ.ker →* Bit) × (χ.ker →* Bit)) :=
    ⟨f.val t,firstPairOfLift χ (first f) (hfirst f),firstPairOfLift χ (second f) (hsecond f)⟩
  have hi : Function.Injective code := by
    intro f g he
    have htEq := congrArg Prod.fst he
    have h₁ := dihedral_lift_eq χ (first f) (first g) (hfirst f) (hfirst g) t hne
      (congrArg (fun x : matchedDihedral => x.val.1) htEq) (congrArg (fun x => x.2.1) he)
    have h₂ := dihedral_lift_eq χ (second f) (second g) (hsecond f) (hsecond g) t hne
      (congrArg (fun x : matchedDihedral => x.val.2) htEq) (congrArg (fun x => x.2.2) he)
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact Subtype.ext (Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x))
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective code hi

private theorem card_cold_exchange_kernel_characters_le {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (hJ : ¬ BinaryCharacterHotExterior 2 J) (χ : J →* Bit)
    (hχ : Function.Surjective χ) :
    (Nat.card (χ.ker →* Bit) : ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b) := by
  let F := χ.ker.map J.subtype
  have hF : F ≤ J := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hidx : F.relIndex J = 2 := by
    have h := Subgroup.relIndex_map_map_of_injective χ.ker (⊤ : Subgroup J) J.subtype_injective
    rw [← MonoidHom.range_eq_map,J.range_subtype,Subgroup.relIndex_top_right,Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr hχ,Subgroup.card_top] at h
    rwa [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at h
  let e := χ.ker.equivMapOfInjective J.subtype J.subtype_injective
  rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
  exact le_of_not_gt (fun hm => hJ ⟨F,hF,hidx.le,hm⟩)

/-- Every cold exterior pays at most three binary character factors for
the common-exchange quotient. -/
theorem card_matched_dihedral_epi_le_of_cold {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (hJ : ¬ BinaryCharacterHotExterior 2 J) :
    (Nat.card {f : J →* matchedDihedral // Function.Surjective f} : ℝ) ≤
      Nat.card matchedDihedral * (2:ℝ)^((153/200:ℝ)*b) := by
  classical
  let C := {f : J →* Bit // Function.Surjective f}
  let D := Σ c : C, ExchangeFibre c.val
  let code (f : {f : J →* matchedDihedral // Function.Surjective f}) : D :=
    ⟨⟨matchedDihedralExchange.comp f.val,matchedDihedralExchange_surjective.comp f.property⟩,
      ⟨f.val,rfl⟩⟩
  have hi : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun z : D => z.2.val) h)
  let : Fintype C := Fintype.ofFinite _
  let p := (2:ℝ)^((51/200:ℝ)*b)
  have hJchar : (Nat.card (J →* Bit) : ℝ) ≤ p :=
    le_of_not_gt (fun hc => hJ ⟨J,le_rfl,by rw [Subgroup.relIndex_self]; decide,hc⟩)
  have hC : (Nat.card C : ℝ) ≤ p :=
    (by exact_mod_cast (Nat.card_le_card_of_injective (Subtype.val : C → J →* Bit)
      Subtype.val_injective) : (Nat.card C:ℝ) ≤ Nat.card (J →* Bit)).trans hJchar
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_sigma] at h
  have hreal : (Nat.card {f : J →* matchedDihedral // Function.Surjective f} : ℝ) ≤
      ∑ c : C, (Nat.card (ExchangeFibre c.val) : ℝ) := by exact_mod_cast h
  apply hreal.trans
  calc
    _ ≤ ∑ _ : C, (Nat.card matchedDihedral : ℝ)*p^2 := by
      apply Finset.sum_le_sum
      intro c _
      apply (by exact_mod_cast card_matched_dihedral_exchange_fibre_le c.val c.property :
        (Nat.card (ExchangeFibre c.val) : ℝ) ≤
          Nat.card matchedDihedral * (Nat.card (c.val.ker →* Bit) : ℝ)^2).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (card_cold_exchange_kernel_characters_le J hJ c.val c.property) _) (Nat.cast_nonneg _)
    _ = (Nat.card C : ℝ)*((Nat.card matchedDihedral : ℝ)*p^2) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    _ ≤ p*((Nat.card matchedDihedral : ℝ)*p^2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by
      rw [show p*((Nat.card matchedDihedral : ℝ)*p^2) = (Nat.card matchedDihedral : ℝ)*(p*p*p) by ring]
      dsimp only [p]
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 2
      ring

/-- info: 'Erdos1162.card_matched_dihedral_epi_le_of_cold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_matched_dihedral_epi_le_of_cold

end Erdos1162
