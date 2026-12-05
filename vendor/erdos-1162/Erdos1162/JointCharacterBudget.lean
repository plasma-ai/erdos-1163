module

public import Erdos1162.AbelianizationOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint binary and ternary character budget

For `F ≤ S_b`, `joint_exterior_character_count_cube_le` bounds the cube of the product of its binary
and ternary character counts by `3^b`. Given `J ≤ S_b` and `d ≥ 1`,
`exists_bounded_index_joint_character_budget` gives uniform bounds `M₂` and `M₃` for those counts on
subgroups of index at most `d` in `J`, with `M₂ ≤ 2^d·A₂`, `M₃ ≤ 3^d·A₃` and `(A₂A₃)^3 ≤ 3^b` for
some positive integers `A₂` and `A₃`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

local instance finiteJointCharacterMonoidHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private theorem card_hom_le_card_restriction_mul {G T : Type} [Group G] [Finite G]
    [Group T] [Finite T] (F : Subgroup G) :
    Nat.card (G →* T) ≤ Nat.card (F →* T) * Nat.card T ^ F.index := by
  classical
  let f (χ : G →* T) : (F →* T) × ((G ⧸ F) → T) :=
    (χ.comp F.subtype,fun c => χ (Quotient.out c))
  have hf : Function.Injective f := by
    intro χ ψ he
    ext g
    let c : G ⧸ F := Quotient.mk _ g
    have h := Quotient.exact (Quotient.out_eq c)
    let a : F := ⟨(Quotient.out c)⁻¹*g,QuotientGroup.leftRel_apply.mp h⟩
    have ha : Quotient.out c * a.val = g := by simp [a]
    calc
      χ g = χ (Quotient.out c) * χ a.val := by rw [← map_mul,ha]
      _ = ψ (Quotient.out c) * ψ a.val := congrArg₂ (· * ·)
        (congrFun (congrArg Prod.snd he) c) (DFunLike.congr_fun (congrArg Prod.fst he) a)
      _ = ψ g := by rw [← map_mul,ha]
  simpa only [Nat.card_prod,Nat.card_fun,Subgroup.index] using Nat.card_le_card_of_injective f hf

private theorem card_hom_le_card_relative_restriction_mul {G T : Type} [Group G] [Finite G]
    [Group T] [Finite T] {F K : Subgroup G} (hle : F ≤ K) :
    Nat.card (K →* T) ≤ Nat.card (F →* T) * Nat.card T ^ F.relIndex K := by
  simpa only [Subgroup.relIndex,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).monoidHomCongrLeftEquiv]
    using card_hom_le_card_restriction_mul (F.subgroupOf K) (T := T)

private theorem card_hom_to_cyclic_le {A T : Type} [CommGroup A] [Finite A]
    [Group T] [Finite T] [IsCyclic T] : Nat.card (A →* T) ≤ Nat.card A := by
  let : NeZero (Nat.card T) := ⟨Nat.card_pos.ne'⟩
  let e : T ≃* Multiplicative (ZMod (Nat.card T)) :=
    mulEquivOfCyclicCardEq (by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  let χ : Multiplicative (ZMod (Nat.card T)) →* ℂ :=
    (ZMod.stdAddChar (N := Nat.card T)).toMonoidHom
  let f (g : A →* T) : AddChar (Additive A) ℂ :=
    AddChar.toMonoidHomEquiv.symm (χ.comp (e.toMonoidHom.comp g))
  have hi : Function.Injective f := by
    intro g h he
    ext a
    apply e.injective
    apply Multiplicative.toAdd.injective
    apply ZMod.injective_stdAddChar
    exact DFunLike.congr_fun (AddChar.toMonoidHomEquiv.symm.injective he) (Multiplicative.ofAdd (Additive.ofMul a))
  apply (Nat.card_le_card_of_injective f hi).trans
  let : Fintype (Additive A) := Fintype.ofFinite _
  rw [Nat.card_congr (Additive.ofMul : A ≃ Additive A)]
  simpa only [Nat.card_eq_fintype_card] using AddChar.card_addChar_le (Additive A) ℂ

/-- Binary and ternary characters share one faithful permutation degree. -/
theorem joint_exterior_character_count_cube_le {b : ℕ} (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod 2)) * Nat.card (F →* Multiplicative (ZMod 3)))^3 ≤ 3^b := by
  let T := Multiplicative (ZMod 2) × Multiplicative (ZMod 3)
  let : IsCyclic T := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,
      Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    decide⟩
  let f : (F →* Multiplicative (ZMod 2)) × (F →* Multiplicative (ZMod 3)) → (F →* T) :=
    fun χ => χ.1.prod χ.2
  have hf : Function.Injective f := by
    intro χ ψ he
    exact Prod.ext
      (MonoidHom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun he x))
      (MonoidHom.ext fun x => congrArg Prod.snd (DFunLike.congr_fun he x))
  have hcount := (Nat.card_le_card_of_injective f hf).trans
    ((Nat.card_congr (Abelianization.lift : (F →* T) ≃ (Abelianization F →* T))).le.trans card_hom_to_cyclic_le)
  rw [Nat.card_prod] at hcount
  exact (Nat.pow_le_pow_left hcount 3).trans (by
    simpa only [Nat.card_fin] using
      card_abelianization_pow_three_le_three_pow (G := F) (Y := Fin b))

/-- Character maxima over bounded-index subgroups use a single faithful
permutation budget after restriction to the intersection. -/
theorem exists_bounded_index_joint_character_budget {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ M₂ M₃ A₂ A₃ : ℕ,
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) ∧
      M₂ ≤ 2^d*A₂ ∧ M₃ ≤ 3^d*A₃ ∧ 0 < A₂ ∧ 0 < A₃ ∧ (A₂*A₃)^3 ≤ 3^b := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let j : P := ⟨J,le_rfl,by simpa using hd⟩
  have hne : (Finset.univ : Finset P).Nonempty := ⟨j,Finset.mem_univ j⟩
  let chars (p : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod p))
  obtain ⟨F₂,_,h₂⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 2 F.val) hne
  obtain ⟨F₃,_,h₃⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 3 F.val) hne
  let F := F₂.val ⊓ F₃.val
  have hi₂ : F.relIndex F₂.val ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right F₂.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans F₃.property.2
  have hi₃ : F.relIndex F₃.val ≤ d := by
    rw [Subgroup.inf_relIndex_right]
    exact (Subgroup.relIndex_le_of_le_right F₃.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans F₂.property.2
  have cap (p : ℕ) (hp : 0 < p) (S : P) (hle : F ≤ S.val)
      (hi : F.relIndex S.val ≤ d) : chars p S.val ≤ p^d*chars p F := by
    let : NeZero p := ⟨hp.ne'⟩
    apply (card_hom_le_card_relative_restriction_mul (T := Multiplicative (ZMod p)) hle).trans
    simp only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    rw [mul_comm (p^d)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hi)
  refine ⟨chars 2 F₂.val,chars 3 F₃.val,chars 2 F,chars 3 F,
    ?_,cap 2 (by decide) F₂ inf_le_left hi₂,cap 3 (by decide) F₃ inf_le_right hi₃,
    Nat.card_pos,Nat.card_pos,joint_exterior_character_count_cube_le F⟩
  intro K hle hindex
  let k : P := ⟨K,hle,hindex⟩
  exact ⟨h₂ k (Finset.mem_univ k),h₃ k (Finset.mem_univ k)⟩

/-- A cube bound `a^3 ≤ 3^b` gives `a ≤ 2^((8/15) b)`, because `3^5 ≤ 2^8`. -/
theorem natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le {a b : ℕ} (h : a^3 ≤ 3^b) :
    (a : ℝ) ≤ (2 : ℝ)^((8/15 : ℝ)*b) := by
  have hnat : a^15 ≤ 2^(8*b) :=
    calc
      a^15 = (a^3)^5 := by rw [← pow_mul]
      _ ≤ (3^b)^5 := Nat.pow_le_pow_left h 5
      _ = 243^b := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      _ ≤ 256^b := Nat.pow_le_pow_left (by norm_num) b
      _ = 2^(8*b) := by rw [pow_mul]; norm_num
  have hpow : ((2 : ℝ)^((8/15 : ℝ)*b))^15 = (2 : ℝ)^(8*b) := by
    rw [← Real.rpow_natCast _ 15,← Real.rpow_mul (by norm_num),← Real.rpow_natCast _ (8*b)]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by norm_num : 15 ≠ 0)).mp ?_
  rw [hpow]
  exact_mod_cast hnat

end Erdos1162

/-- info: 'Erdos1162.exists_bounded_index_joint_character_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_bounded_index_joint_character_budget
