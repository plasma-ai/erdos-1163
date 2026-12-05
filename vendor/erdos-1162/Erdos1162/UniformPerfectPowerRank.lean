module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Rank
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rank of a power of a perfect group

For a finite perfect group `S` and finite index set `ι`, `rank_perfect_power_le` gives
`rk(S^ι) ≤ 2 rk(S) (⌊log₂(|ι| + 1)⌋ + 1)`. The proof uses binary labels and a criterion for a
subgroup of a finite product of perfect groups to equal the product. The subgroup must project onto
each factor and, for each pair of distinct coordinates, realize every value at the first with
identity at the second.
-/

public section

set_option autoImplicit false

namespace Erdos1162

/-- Pairwise full projections into perfect factors force the entire
finite product. -/
private theorem subgroup_eq_top_of_pairwise_full {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Group.IsPerfect (S i)]
    (H : Subgroup (∀ i, S i))
    (hproj : ∀ i (x : S i), ∃ f ∈ H, f i = x)
    (hpair : ∀ i j, i ≠ j → ∀ x : S i, ∃ f ∈ H, f i = x ∧ f j = 1) :
    H = ⊤ := by
  classical
  let f (i : ι) : H →* S i := (Pi.evalMonoidHom S i).comp H.subtype
  have hnormal (s : Finset ι) : (s.inf fun j => (f j).ker).Normal := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      infer_instance
    | insert j s _ ih =>
      rw [Finset.inf_insert]
      let : (s.inf fun j => (f j).ker).Normal := ih
      infer_instance
  have hfull (i : ι) (s : Finset ι) (hi : i ∉ s) :
      (s.inf fun j => (f j).ker).map (f i) = ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      apply Subgroup.map_top_of_surjective
      intro x
      obtain ⟨y,hy,he⟩ := hproj i x
      exact ⟨⟨y,hy⟩,he⟩
    | insert j s _ ih =>
      have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
      have his : i ∉ s := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
      have hj : (f j).ker.map (f i) = ⊤ := by
        apply top_unique
        intro x _
        obtain ⟨y,hy,hei,hej⟩ := hpair i j hij x
        exact ⟨⟨y,hy⟩,hej,hei⟩
      let K : Subgroup H := s.inf fun k => (f k).ker
      let : K.Normal := hnormal s
      have hK : K.map (f i) = ⊤ := ih his
      have hc : (⁅(f j).ker,K⁆ : Subgroup H).map (f i) = ⊤ := by
        rw [Subgroup.map_commutator,hj,hK,← commutator_def,Group.IsPerfect.commutator_eq_top]
      rw [Finset.inf_insert]
      apply top_unique
      rw [← hc]
      exact Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
  apply top_unique
  intro x _
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  let A : Subgroup H := (Finset.univ.erase i).inf fun j => (f j).ker
  have hA : A.map (f i) = ⊤ := hfull i _ (Finset.notMem_erase i Finset.univ)
  have hx : x i ∈ A.map (f i) := hA ▸ Subgroup.mem_top _
  obtain ⟨y,hy,he⟩ := hx
  have hsingle : y.val = Pi.mulSingle i (x i) := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact he
    · rw [Pi.mulSingle_eq_of_ne hji]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩
      exact (Finset.inf_le (f := fun k => (f k).ker) hj) hy
  rw [← hsingle]
  exact y.property

/-- Binary labels and a fixed generating set for the perfect factor give
a logarithmic generator bound independently of the order of that factor. -/
theorem rank_perfect_power_le {ι S : Type*} [Finite ι]
    [Group S] [Finite S] [Group.IsPerfect S] :
    Group.rank (ι → S) ≤ 2*Group.rank S*(Nat.log 2 (Nat.card ι+1)+1) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let k := Nat.log 2 (Nat.card ι+1)+1
  have hk : 0 < k := Nat.succ_pos _
  let code : ι ↪ (Fin k → Bool) := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.card_eq_fintype_card]
    exact (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le)).some
  obtain ⟨G,hG,hgen⟩ := Group.rank_spec S
  let t (l : (Fin k × Bool) × G) (i : ι) : S :=
    if code i l.1.1 = l.1.2 then l.2.val else 1
  let A := Finset.univ.image t
  let H := Subgroup.closure (A : Set (ι → S))
  have ht (l : (Fin k × Bool) × G) : t l ∈ H :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
  let ev (i : ι) : (ι → S) →* S := Pi.evalMonoidHom (fun _ : ι => S) i
  have hfull (i : ι) (K : Subgroup (ι → S))
      (h : ∀ g : G, ∃ u ∈ K, u i = g.val) (x : S) : ∃ u ∈ K, u i = x := by
    suffices hK : K.map (ev i) = ⊤ by
      have hx : x ∈ K.map (ev i) := hK ▸ Subgroup.mem_top x
      exact hx
    apply top_unique
    rw [← hgen]
    exact (Subgroup.closure_le _).mpr (fun g hg => h ⟨g,hg⟩)
  have hproj (i : ι) (x : S) : ∃ f ∈ H, f i = x := by
    apply hfull i H _ x
    intro g
    let b : Fin k := ⟨0,hk⟩
    exact ⟨t ((b,code i b),g),ht _,by simp [t]⟩
  have hpair (i j : ι) (hij : i ≠ j) (x : S) : ∃ f ∈ H, f i = x ∧ f j = 1 := by
    obtain ⟨b,hb⟩ : ∃ b, code i b ≠ code j b := by
      by_contra! h
      exact hij (code.injective (funext h))
    let K := H ⊓ (ev j).ker
    have hK (g : G) : ∃ u ∈ K, u i = g.val := by
      refine ⟨t ((b,code i b),g),⟨ht _,?_⟩,by simp [t]⟩
      change t ((b,code i b),g) j = 1
      simp [t,Ne.symm hb]
    obtain ⟨y,hy,hei⟩ := hfull i K hK x
    exact ⟨y,hy.1,hei,hy.2⟩
  have htop : H = ⊤ := subgroup_eq_top_of_pairwise_full (fun _ : ι => S) H hproj hpair
  refine (Group.rank_le (S := A) htop).trans (Finset.card_image_le.trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,hG]
  change k*2*Group.rank S = 2*Group.rank S*k
  ac_rfl

end Erdos1162

/-- info: 'Erdos1162.rank_perfect_power_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.rank_perfect_power_le
