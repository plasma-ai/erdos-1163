module

public import Erdos1162.IndependentCoordinates
public import Erdos1162.DerivedSuffixNormalBudget
public import Erdos1162.NormalGenerationExcess
public import Erdos1162.SubdirectNormalGenQuarter
public import Erdos1162.PGroupAbelianQuotient
public import Erdos1162.DegreeEightOrdinaryRank
public import Erdos1162.TransitivePGroupNormalGeneration
import Mathlib.Tactic

/-!
# Rank budget for binary suffix quotients

For quotients `V i` of transitive 2-groups `U i` of positive degrees `n i`,
`exists_tail_rank_budget` chooses coordinates `T` onto whose product a subdirect subgroup `A`
surjects. Assuming `DependentProperPrice V n U e`, it gives `rank A ≤ e w / 4 + (∑ n i - w) / 2`,
where `w` sums the degrees of nonabelian coordinates outside `T`. The price holds for `e = 3` and,
under the proper-normal excess profile and the corresponding exclusions on the source groups with
nonabelian quotients, for `e = 5/4` or `1`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Classical BigOperators

namespace Erdos1162.BinaryPositiveEpimorphism


private theorem transitive_binary_normalGen_le_half {n : ℕ}
    (U : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive U (Fin n)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ (n : ℝ)/2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.cast_ofNat] using normalGenerationNumber_le_div_of_isPGroup hU N

private theorem normalGen_le_comap_of_surjective {G Q : Type} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (hq : Function.Surjective q) (M : Subgroup Q) [M.Normal] :
    normalGenerationNumber M ≤ normalGenerationNumber (M.comap q) := by
  let : (M.comap q).Normal := (inferInstance : M.Normal).comap q
  have h := normalGenerationNumber_map_le q hq (M.comap q)
  rwa [Subgroup.map_comap_eq_self_of_surjective hq] at h

private theorem proper_comap_of_surjective {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) (M : Subgroup Q) (hM : M ≠ ⊤) :
    M.comap q ≠ ⊤ := by
  intro h
  have he := Subgroup.map_comap_eq_self_of_surjective hq M
  rw [h,Subgroup.map_top_of_surjective q hq] at he
  exact hM he.symm

private theorem abelian_quotient_normalGen_le_half {n : ℕ}
    (U : Subgroup (Equiv.Perm (Fin n))) (hU : IsPGroup 2 U)
    {Q : Type} [Group Q] [Finite Q] (q : U →* Q) (hq : Function.Surjective q)
    (hcomm : ∀ x y : Q, x*y = y*x) (M : Subgroup Q) [M.Normal] :
    (normalGenerationNumber M : ℝ) ≤ (n : ℝ)/2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative Q := ⟨⟨hcomm⟩⟩
  have hc : Nat.card Q ≤ 2^(n/2) := by
    simpa only [Nat.card_fin] using card_le_pow_of_isPGroup_of_surjective (Y := Fin n) hU q hq
  have hm := M.card_le_card_group.trans hc
  have hlog : Real.logb 2 (Nat.card M) ≤ ((n/2 : ℕ) : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) ?_).mpr
    · rw [Real.rpow_natCast]
      exact_mod_cast hm
    · exact_mod_cast (Nat.card_pos (α := M))
  have hf : ((n/2 : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self n 2
  exact (normalGenerationNumber_le_logb_card M).trans (hlog.trans hf)

private theorem product_rank_le_half_sum {I : Type} [Fintype I]
    (W : I → Type) [∀ i, Group (W i)] [∀ i, Finite (W i)]
    [∀ i, Group.IsNilpotent (W i)] (n : I → ℕ)
    (hhalf : ∀ i (M : Subgroup (W i)), M.Normal → (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/2) :
    (Group.rank (∀ i, W i) : ℝ) ≤ (∑ i, (n i : ℝ))/2 := by
  classical
  let Q := ∀ i, W i
  let H : SubdirectFamily W := ⟨⊤,by
    intro i y
    exact ⟨⟨Pi.mulSingle i y,Subgroup.mem_top _⟩,Pi.mulSingle_eq_same _ _⟩⟩
  have h := SubdirectNormalGenQuarter.normalGen_top_le_quarter W H (fun i => 2*n i)
    (fun i M hM => by have hh := hhalf i M hM; push_cast; linarith only [hh])
  have he : normalGenerationNumber (⊤ : Subgroup H.val) = Group.rank Q := by
    rw [normalGenerationNumber_top_eq_rank]
    exact Group.rank_congr Subgroup.topEquiv
  rw [he] at h
  push_cast at h
  rw [← Finset.mul_sum] at h
  linarith only [h]

variable {t : ℕ} (V : Fin t → Type) [∀ i, Group (V i)] [∀ i, Finite (V i)]

/-- The only local rank input for a dependent nonabelian column is a bound
for proper ambient normal subgroups in the original action. -/
def DependentProperPrice (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (e : ℝ) : Prop :=
  ∀ i, ¬ AbelianQuotientWord.IsAbelian V i → ∀ M : Subgroup (U i), M.Normal → M ≠ ⊤ →
    (normalGenerationNumber M : ℝ) ≤ e*(n i : ℝ)/4

set_option linter.unusedVariables false in
/-- Select a full projected tail on the actual quotient source and use
proper original normals for the complementary nonabelian coordinates. -/
theorem exists_tail_rank_budget (n : Fin t → ℕ) (hpos : ∀ i, 0 < n i)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i)))
    (q : ∀ i, U i →* V i) (hq : ∀ i, Function.Surjective (q i))
    (A : Subgroup (∀ i, V i)) (hA : ∀ i, Function.Surjective (fun a : A => a.val i))
    (e : ℝ) (hprice : DependentProperPrice V n U e) :
    ∃ T : Finset (Fin t), Function.Surjective (finsetRestrictHom V A T) ∧
      (Group.rank A : ℝ) ≤ e*(dependentWidth V n T : ℝ)/4+
        (((∑ i, n i) - dependentWidth V n T : ℕ) : ℝ)/2 := by
  classical
  obtain ⟨T,hT⟩ := exists_isMaximalIndependentNonabelian A
  refine ⟨T,hT.1.2,?_⟩
  let f := finsetRestrictHom V A T
  let K := f.ker
  let d := dependentWidth V n T
  let a := ∑ i : Fin t, if AbelianQuotientWord.IsAbelian V i then n i else 0
  let s := ∑ i : Fin t, if i ∈ T then n i else 0
  have hwidth : d + a + s = ∑ i, n i := by
    dsimp only [d,a,s,dependentWidth]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · have hna := hT.1.1 i hi
      simp [dependentWeight,hi,hna]
    · by_cases ha : AbelianQuotientWord.IsAbelian V i <;> simp [dependentWeight,hi,ha]
  have hwidthR : (((∑ i, n i) - d : ℕ) : ℝ) = (a : ℝ)+s := by
    exact_mod_cast (show (∑ i, n i) - d = a+s by omega)
  let (i : Fin t) : Group.IsNilpotent (V i) := ((hU i).of_surjective (q i) (hq i)).isNilpotent
  let (i : Fin t) : MulAction.IsPretransitive (U i) (Fin (n i)) := htrans i
  have hhalf (i : Fin t) (M : Subgroup (V i)) (hM : M.Normal) :
      (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/2 := by
    let : M.Normal := hM
    let : (M.comap (q i)).Normal := hM.comap (q i)
    exact (show (normalGenerationNumber M : ℝ) ≤ normalGenerationNumber (M.comap (q i)) by
      exact_mod_cast normalGen_le_comap_of_surjective (q i) (hq i) M).trans
      (transitive_binary_normalGen_le_half (U i) (hU i) _)
  have htail0 := product_rank_le_half_sum (fun i : T => V i.val) (fun i => n i.val)
    (fun i => hhalf i.val)
  have htailSum : (∑ i : T, (n i.val : ℝ)) = s := by
    have h : (∑ i : T, n i.val) = s := by
      dsimp only [s]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ T)) (by simp) n).symm
    exact_mod_cast h
  have htail : (normalGenerationNumber ((⊤ : Subgroup A).map f) : ℝ) ≤ (s : ℝ)/2 := by
    rw [Subgroup.map_top_of_surjective f hT.1.2, normalGenerationNumber_top_eq_rank]
    rw [htailSum] at htail0
    exact htail0
  let M (i : Fin t) := (K ⊓ supportFiltration A (i.val+1)).map (coordinateProjection A i)
  let cost (i : Fin t) : ℝ :=
    (e/4)*(dependentWeight V n T i : ℝ) +
      ((if AbelianQuotientWord.IsAbelian V i then n i else 0 : ℕ) : ℝ)/2
  have hcost (i : Fin t) : (normalGenerationNumber (M i) : ℝ) ≤ cost i := by
    let : (M i).Normal := Subgroup.Normal.map inferInstance (coordinateProjection A i) (hA i)
    by_cases hi : i ∈ T
    · have ht : M i = ⊥ := by
        apply le_antisymm _ bot_le
        rintro _ ⟨x,hx,rfl⟩
        exact Subgroup.mem_bot.mpr (congrFun (MonoidHom.mem_ker.mp hx.1) (⟨i,hi⟩ : T))
      rw [ht,normalGenerationNumber_bot]
      simp [cost,dependentWeight,hi,hT.1.1 i hi]
    · by_cases ha : AbelianQuotientWord.IsAbelian V i
      · simpa [cost,dependentWeight,hi,ha] using
          abelian_quotient_normalGen_le_half (U i) (hU i) (q i) (hq i) ha (M i)
      · have hp : M i ≠ ⊤ := map_coordinateProjection_ne_top_of_isMaximalIndependentNonabelian A hT hi ha
          (K ⊓ supportFiltration A (i.val+1)) inf_le_left
        let : ((M i).comap (q i)).Normal := (inferInstance : (M i).Normal).comap (q i)
        have hb := hprice i ha _ inferInstance (proper_comap_of_surjective (q i) (hq i) (M i) hp)
        have hnM : (normalGenerationNumber (M i) : ℝ) ≤ normalGenerationNumber ((M i).comap (q i)) := by
          exact_mod_cast normalGen_le_comap_of_surjective (q i) (hq i) (M i)
        have he : cost i = e*(n i : ℝ)/4 := by
          simp [cost,dependentWeight,hi,ha]
          ring
        exact (hnM.trans hb).trans_eq he.symm
  have hkernel : (normalGenerationNumber K : ℝ) ≤ e*(d:ℝ)/4+(a:ℝ)/2 := by
    calc
      _ ≤ ∑ i, (normalGenerationNumber (M i) : ℝ) := by
        exact_mod_cast normalGen_le_sum_prefix_images V A hA K
      _ ≤ ∑ i, cost i := Finset.sum_le_sum fun i _ => hcost i
      _ = _ := by
        dsimp only [cost,d,a,dependentWidth]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
        push_cast
        ring
  have hgen := normalGenerationNumber_le_inf_ker_add_map f hT.1.2 (⊤ : Subgroup A)
  rw [normalGenerationNumber_top_eq_rank, top_inf_eq] at hgen
  have hr : (Group.rank A : ℝ) ≤ (normalGenerationNumber K : ℝ)+normalGenerationNumber ((⊤ : Subgroup A).map f) :=
    by exact_mod_cast hgen
  change (Group.rank A : ℝ) ≤ e*(d:ℝ)/4+(((∑ i,n i)-d : ℕ):ℝ)/2
  rw [hwidthR]
  linarith only [hr,hkernel,htail]

omit [∀ i, Finite (V i)] in
/-- The exceptional coefficient pays the general half-degree bound. -/
theorem dependentProperPrice_three (n : Fin t → ℕ) (hpos : ∀ i, 0 < n i)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) :
    DependentProperPrice V n U 3 := by
  intro i _ M hM _
  let : MulAction.IsPretransitive (U i) (Fin (n i)) := htrans i
  let : M.Normal := hM
  have hh := transitive_binary_normalGen_le_half (U i) (hU i) M
  have hn : (0 : ℝ) < n i := Nat.cast_pos.mpr (hpos i)
  linarith only [hh,hn]

/-- Only above-quarter proper normal subgroups need an excess classification. -/
def ProperNormalExcessProfile (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) : Prop :=
  ∀ i (M : Subgroup (U i)), M.Normal → M ≠ ⊤ → (n i : ℝ)/4 < normalGenerationNumber M →
    HasExcess (U i) (n i) 2 ∧ (n i = 8 ∨ 16 ≤ n i) ∧
      (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/4+1

/-- The maximum priority at the deleted head determines which excess can
still occur among nonabelian suffix quotients. -/
def SourceRankBranch (n : Fin t → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i))))
    (e : ℝ) : Prop :=
  e = 3 ∨
    (e = 5/4 ∧ ∀ i, ¬ AbelianQuotientWord.IsAbelian V i →
      ¬ (HasExcess (U i) (n i) 2 ∧ n i = 8)) ∨
    (e = 1 ∧ ∀ i, ¬ AbelianQuotientWord.IsAbelian V i →
      ¬ HasExcess (U i) (n i) 2)

omit [∀ i, Finite (V i)] in
/-- Turn the proper-normal excess profiles into the three exact suffix prices. -/
theorem dependentProperPrice_of_excess_profile (n : Fin t → ℕ) (hpos : ∀ i, 0 < n i)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i)))
    (hprofile : ProperNormalExcessProfile n U) {e : ℝ} (hbranch : SourceRankBranch V n U e) :
    DependentProperPrice V n U e := by
  rcases hbranch with he | ⟨he,hno⟩ | ⟨he,hno⟩
  · subst e
    exact dependentProperPrice_three V n hpos U hU htrans
  · subst e
    intro i hna M hM hproper
    by_cases hhigh : (n i : ℝ)/4 < normalGenerationNumber M
    · obtain ⟨hexcess,hdegree,hbound⟩ := hprofile i M hM hproper hhigh
      have hlarge : 16 ≤ n i := hdegree.resolve_left (fun h8 => hno i hna ⟨hexcess,h8⟩)
      have hlargeR : (16:ℝ) ≤ n i := by exact_mod_cast hlarge
      linarith only [hbound,hlargeR]
    · linarith only [le_of_not_gt hhigh,Nat.cast_nonneg (α := ℝ) (n i)]
  · subst e
    intro i hna M hM hproper
    by_contra! hhigh
    have hh : (n i : ℝ)/4 < normalGenerationNumber M := by simpa only [one_mul] using hhigh
    exact hno i hna (hprofile i M hM hproper hh).1

/-- info: 'Erdos1162.BinaryPositiveEpimorphism.exists_tail_rank_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_tail_rank_budget

end Erdos1162.BinaryPositiveEpimorphism
