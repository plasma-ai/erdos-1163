module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.QuotientMapMomentBound
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Exteriors with many binary characters are rare

`BinaryCharacterHotExterior d J` means that `J ≤ S_b` has a subgroup of index at most `d` with more
than `2^((51/200)b)` characters to `ZMod 2`. Assume that for every `δ > 0`, the number of subgroups
of `S_n` is eventually at most `2^((1/16+δ)n²)`. For each fixed `d`,
`binary_character_hot_exterior_card_eventually` gives `ε > 0` such that these exteriors number at
most `2^((1/16-ε)b²)` for all sufficiently large `b`.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The exterior has a bounded-index subgroup with a large binary character count. -/
@[expose] def BinaryCharacterHotExterior (d : ℕ) {b : ℕ} (J : Subgroup (Perm (Fin b))) : Prop :=
  ∃ F : Subgroup (Perm (Fin b)), F ≤ J ∧ F.relIndex J ≤ d ∧
    (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)

private abbrev BinaryLocal := (⊤ : Subgroup (Perm (Fin 2)))

private theorem card_binaryLocal : Nat.card BinaryLocal = 2 := by
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
  decide

private theorem binary_character_card_le_quotient_maps {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* Multiplicative (ZMod 2)) ≤ Nat.card (OrbitQuotientMap J BinaryLocal) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.card BinaryLocal).Prime := ⟨by rw [card_binaryLocal]; decide⟩
  let : IsCyclic BinaryLocal := isCyclic_of_prime_card card_binaryLocal
  let e : Multiplicative (ZMod 2) ≃* BinaryLocal := mulEquivOfCyclicCardEq (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, card_binaryLocal])
  rw [Nat.card_congr e.monoidHomCongrRightEquiv]
  let one : J →* (BinaryLocal ⧸ (⊤ : Subgroup BinaryLocal)) := 1
  have hone : Function.Surjective one := by
    let : Subsingleton (BinaryLocal ⧸ (⊤ : Subgroup BinaryLocal)) := QuotientGroup.subsingleton_quotient_top
    exact fun x => ⟨1,Subsingleton.elim _ _⟩
  let : Nontrivial BinaryLocal := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_binaryLocal]; decide)
  let encode (f : J →* BinaryLocal) : OrbitQuotientMap J BinaryLocal :=
    if hf : Function.Surjective f then
      ⟨⟨⊥,inferInstance⟩, ⟨(QuotientGroup.mk' ⊥).comp f,(QuotientGroup.mk'_surjective ⊥).comp hf⟩⟩
    else ⟨⟨⊤,inferInstance⟩,⟨one,hone⟩⟩
  have htrivial (f : J →* BinaryLocal) (hf : ¬ Function.Surjective f) : f = 1 := by
    rw [← MonoidHom.range_eq_top] at hf
    have hr := f.range.eq_bot_or_eq_top_of_prime_card.resolve_right hf
    apply MonoidHom.ext
    intro x
    have hx : f x ∈ f.range := ⟨x,rfl⟩
    simpa only [hr,Subgroup.mem_bot,MonoidHom.one_apply] using hx
  have hi : Function.Injective encode := by
    intro f g hfg
    by_cases hf : Function.Surjective f <;> by_cases hg : Function.Surjective g
    · simp only [encode,hf,hg,dite_eq_left] at hfg
      have he := eq_of_heq (Sigma.mk.inj_iff.mp hfg).2
      apply MonoidHom.ext
      intro x
      apply (QuotientGroup.quotientBot (G := BinaryLocal)).symm.injective
      exact congrArg (fun m : {q : J →* (BinaryLocal ⧸ (⊥ : Subgroup BinaryLocal)) //
        Function.Surjective q} => m.val x) he
    · exfalso
      simpa [encode,hf,hg] using congrArg (fun x : OrbitQuotientMap J BinaryLocal => x.1.val) hfg
    · exfalso
      simpa [encode,hf,hg] using congrArg (fun x : OrbitQuotientMap J BinaryLocal => x.1.val) hfg
    · exact (htrivial f hf).trans (htrivial g hg).symm
  let : Finite (OrbitQuotientMap J BinaryLocal) :=
    Finite.of_injective (quotientFibreEmbedding J) (quotientFibreEmbedding J).injective
  exact Nat.card_le_card_of_injective encode hi

/-- Every overgroup of relative index at most d is determined by d
representatives of its cosets, padding the list with the identity. -/
private theorem card_bounded_index_overgroups {G : Type} [Group G] [Finite G]
    (F : Subgroup G) (d : ℕ) :
    Nat.card {J : Subgroup G // F ≤ J ∧ F.relIndex J ≤ d} ≤ Nat.card G^d := by
  classical
  let A := {J : Subgroup G // F ≤ J ∧ F.relIndex J ≤ d}
  let H (J : A) := F.subgroupOf J.val
  let e (J : A) : (J.val ⧸ H J) ↪ Fin d :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb J.property.2)
  let r (J : A) : Fin d → (J.val ⧸ H J) :=
    Function.extend (e J) id (fun _ => QuotientGroup.mk (1 : J.val))
  let s (J : A) (i : Fin d) : G := (r J i).out.val
  have hs (J : A) : Subgroup.closure ((F : Set G) ∪ Set.range (s J)) = J.val := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro x (hx | ⟨i,rfl⟩)
      · exact J.property.1 hx
      · exact (r J i).out.property
    · intro x hx
      let j : J.val := ⟨x,hx⟩
      let q : J.val ⧸ H J := QuotientGroup.mk j
      let i := e J q
      have hr : r J i = q := (e J).injective.extend_apply _ _ _
      have hout : QuotientGroup.mk (s := H J) (r J i).out = r J i :=
        Quotient.out_eq (r J i)
      have he : QuotientGroup.mk (s := H J) (r J i).out = QuotientGroup.mk j :=
        hout.trans hr
      have hf : (s J i)⁻¹ * x ∈ F := by
        have hm := QuotientGroup.eq.mp he
        exact hm
      have hsi : s J i ∈ Subgroup.closure ((F : Set G) ∪ Set.range (s J)) :=
        Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
      have hfi : (s J i)⁻¹ * x ∈ Subgroup.closure ((F : Set G) ∪ Set.range (s J)) :=
        Subgroup.subset_closure (Or.inl hf)
      simpa only [← mul_assoc,mul_inv_cancel,one_mul] using
        (Subgroup.closure _).mul_mem hsi hfi
  have hi : Function.Injective s := fun x y he => by
    apply Subtype.ext
    rw [← hs x, ← hs y, he]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective s hi

private theorem hot_exterior_card_le (b d : ℕ) :
    Nat.card {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J} ≤
      Nat.card {F : Subgroup (Perm (Fin b)) //
        (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)} * b.factorial^d := by
  classical
  let G := Perm (Fin b)
  let Hot := {F : Subgroup G // (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)}
  let Over (F : Hot) := {J : Subgroup G // F.val ≤ J ∧ F.val.relIndex J ≤ d}
  let A := {J : Subgroup G // BinaryCharacterHotExterior d J}
  let f (J : A) : Σ F : Hot, Over F :=
    ⟨⟨J.property.choose,J.property.choose_spec.2.2⟩,
      ⟨J.val,J.property.choose_spec.1,J.property.choose_spec.2.1⟩⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun x : Σ F : Hot, Over F => x.2.val) h)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma] at hc
  apply hc.trans
  calc
    _ ≤ ∑ F : Hot, b.factorial^d := by
      apply Finset.sum_le_sum
      intro F _
      simpa only [G,Nat.card_perm,Nat.card_fin] using card_bounded_index_overgroups F.val d
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
      rfl

private theorem hot_character_card_le_moment (b : ℕ) :
    (Nat.card {F : Subgroup (Perm (Fin b)) //
      (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)}:ℝ) ≤
      ∑ J : Subgroup (Perm (Fin b)),
        if (2:ℝ)^((51/200:ℝ)*b) ≤ (Nat.card (OrbitQuotientMap J BinaryLocal):ℝ) then
          (Nat.card (OrbitQuotientMap J BinaryLocal):ℝ) else 0 := by
  classical
  let Exterior := Subgroup (Perm (Fin b))
  let Hot := {F : Exterior // (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)}
  let e : Hot ↪ Exterior := ⟨Subtype.val,Subtype.val_injective⟩
  let weight (J : Exterior) : ℝ := Nat.card (OrbitQuotientMap J BinaryLocal)
  let contribution (J : Exterior) : ℝ := if (2:ℝ)^((51/200:ℝ)*b) ≤ weight J then weight J else 0
  change (Nat.card Hot:ℝ) ≤ ∑ J : Exterior, contribution J
  calc
    _ = ∑ _F : Hot, (1:ℝ) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    _ ≤ ∑ F : Hot, contribution F.val := by
      apply Finset.sum_le_sum
      intro F _
      have hm : (Nat.card (F.val →* Multiplicative (ZMod 2)):ℝ) ≤ weight F.val := by
        dsimp only [weight]
        exact_mod_cast binary_character_card_le_quotient_maps F.val
      have hweight := F.property.le.trans hm
      rw [show contribution F.val = weight F.val by dsimp only [contribution]; rw [ite_eq_left hweight]]
      exact (Real.one_le_rpow (by norm_num) (by positivity)).trans hweight
    _ = ∑ J ∈ (Finset.univ : Finset Hot).map e, contribution J := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro J _ _
      dsimp only [contribution,weight]
      split_ifs <;> positivity)

/-- A fixed list of permutations adds an arbitrarily small quadratic cost. -/
private theorem eventually_factorial_power_le (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, (b.factorial:ℝ)^d ≤ (2:ℝ)^(η*(b:ℝ)^2) := by
  let c := η/((d:ℝ)+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c*(d:ℝ) ≤ η := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : (d:ℝ) ≤ d+1) hc.le
    rwa [show c*((d:ℝ)+1) = η by dsimp [c]; exact div_mul_cancel₀ _ (by positivity)] at h
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 0 1 hc] with b hb
  replace hb : ((b+0:ℕ):ℝ)^1*(2:ℝ)^(-c*b) ≤ ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  have hbase : (b:ℝ) ≤ (2:ℝ)^(c*b) := by
    have h1 : (2:ℝ)^(-(c/2)*b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg b))
    have hp : (b:ℝ)*(2:ℝ)^(-c*b) ≤ 1 :=
      (by simpa only [Nat.add_zero,pow_one,Nat.zero_add,Nat.cast_one,one_mul] using hb :
        (b:ℝ)*(2:ℝ)^(-c*b) ≤ (2:ℝ)^(-(c/2)*b)).trans h1
    calc
      (b:ℝ) = ((b:ℝ)*(2:ℝ)^(-c*b))*(2:ℝ)^(c*b) := by
        rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),neg_mul,neg_add_cancel,
          Real.rpow_zero,mul_one]
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2:ℝ)^(c*b))
  calc
    _ ≤ ((b:ℝ)^b)^d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le_pow b) _
    _ = (b:ℝ)^(b*d) := by rw [pow_mul]
    _ ≤ ((2:ℝ)^(c*b))^(b*d) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    _ = (2:ℝ)^((c*d)*(b:ℝ)^2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hcd (sq_nonneg _))

/-- The binary moment leaves a quadratic saving after reconstructing each
exterior from a subgroup of bounded index. -/
theorem binary_character_hot_exterior_card_eventually (d : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J}:ℝ) ≤
        (2:ℝ)^((1/16-ε)*(b:ℝ)^2) := by
  obtain ⟨ε,hε,hhot⟩ := exists_eventually_sum_card_orbitQuotientMap_le hcoarse 2 BinaryLocal
    (σ := 51/200) (by norm_num)
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [hhot,eventually_factorial_power_le d (show 0 < ε/2 by positivity)]
    with b hmoment hfactorial
  rw [Nat.cast_sum,Finset.sum_filter] at hmoment
  have hcount := (Nat.cast_le (α := ℝ)).mpr (hot_exterior_card_le b d)
  push_cast at hcount
  apply hcount.trans
  calc
    _ ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2)*(2:ℝ)^((ε/2)*(b:ℝ)^2) :=
      mul_le_mul ((hot_character_card_le_moment b).trans hmoment) hfactorial (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- info: 'Erdos1162.binary_character_hot_exterior_card_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_character_hot_exterior_card_eventually

end Erdos1162
