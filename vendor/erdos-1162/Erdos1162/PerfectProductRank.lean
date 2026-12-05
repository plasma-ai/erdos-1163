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
# Rank of products of bounded perfect groups

A subgroup of a finite product of perfect groups is the whole product once it has full projections
and realizes each coordinate value together with the identity at any one other coordinate. Labelling
coordinates in binary, `bounded_perfect_product_rank_le` bounds the rank of a product of perfect
groups of order at most `B` indexed by `ι` by `2B(log₂(|ι|+1)+1)`, and
`bounded_perfect_layer_rank_le` bounds the rank of such a product with at most `Bn` factors by
`2B(log₂(B+1)+2)(log₂(n+2)+1)`.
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

/-- Binary labels use at most two copies of the factor-size bound per bit
to generate a product of bounded perfect groups. -/
theorem bounded_perfect_product_rank_le {ι : Type*} [Finite ι] {B : ℕ} (S : ι → Type*)
    [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, Group.IsPerfect (S i)]
    (hB : ∀ i, Nat.card (S i) ≤ B) :
    Group.rank (∀ i, S i) ≤ 2*B*(Nat.log 2 (Nat.card ι+1)+1) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (S i) := Fintype.ofFinite _
  let k := Nat.log 2 (Nat.card ι+1)+1
  have hk : 0 < k := Nat.succ_pos _
  let code : ι ↪ (Fin k → Bool) := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.card_eq_fintype_card]
    exact (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le)).some
  let index (i : ι) : S i ↪ Fin B := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hB i)).some
  let value (i : ι) (j : Fin B) : S i :=
    if h : ∃ x, index i x = j then h.choose else 1
  have hvalue (i : ι) (x : S i) : value i (index i x) = x := by
    dsimp only [value]
    split
    · rename_i h
      exact (index i).injective h.choose_spec
    · rename_i h
      exact False.elim (h ⟨x,rfl⟩)
  let t (l : (Fin k × Bool) × Fin B) (i : ι) : S i :=
    if code i l.1.1 = l.1.2 then value i l.2 else 1
  let A := Finset.univ.image t
  let H := Subgroup.closure (A : Set (∀ i, S i))
  have ht (l : (Fin k × Bool) × Fin B) : t l ∈ H :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
  have hproj (i : ι) (x : S i) : ∃ f ∈ H, f i = x := by
    let b : Fin k := ⟨0,hk⟩
    refine ⟨t ((b,code i b),index i x),ht _,?_⟩
    simp [t,hvalue]
  have hpair (i j : ι) (hij : i ≠ j) (x : S i) :
      ∃ f ∈ H, f i = x ∧ f j = 1 := by
    have hex : ∃ b, code i b ≠ code j b := by
      by_contra! h
      exact hij (code.injective (funext h))
    obtain ⟨b,hb⟩ := hex
    refine ⟨t ((b,code i b),index i x),ht _,?_,?_⟩
    · simp [t,hvalue]
    · simp [t,Ne.symm hb]
  have hgen : H = ⊤ := subgroup_eq_top_of_pairwise_full S H hproj hpair
  refine (Group.rank_le (S := A) hgen).trans (Finset.card_image_le.trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  change k*2*B = 2*B*k
  ac_rfl

/-- A direct product of bounded perfect groups on at most B*n coordinates
has logarithmic rank in n, with a constant depending only on B. -/
theorem bounded_perfect_layer_rank_le {G ι : Type*} [Group G] [Finite G] [Finite ι]
    (F : ι → Type*) [∀ i, Group (F i)] [∀ i, Finite (F i)] [∀ i, Group.IsPerfect (F i)]
    (e : G ≃* (∀ i, F i)) (B n : ℕ) (hcount : Nat.card ι ≤ B*n)
    (hsize : ∀ i, Nat.card (F i) ≤ B) :
    Group.rank G ≤ 2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (n+2)+1) := by
  rw [Group.rank_congr e]
  have hx := bounded_perfect_product_rank_le F hsize
  apply hx.trans
  let a := Nat.log 2 (B+1)+1
  let l := Nat.log 2 (n+2)+1
  have ha : B+1 < 2^a := Nat.lt_pow_succ_log_self (by decide) _
  have hl : n+2 < 2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hm : Nat.card ι+1 < 2^(a+l) := by
    rw [pow_add]
    calc
      _ ≤ (B+1)*(n+2) := by nlinarith only [hcount,Nat.zero_le B,Nat.zero_le n]
      _ < _ := Nat.mul_lt_mul'' ha hl
  have hk := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (show Nat.card ι+1 ≠ 0 by positivity)).mpr hm
  change 2*B*(Nat.log 2 (Nat.card ι+1)+1) ≤ 2*B*(a+1)*l
  rw [Nat.mul_assoc (2*B)]
  apply Nat.mul_le_mul_left
  have hl₁ : 1 ≤ l := Nat.succ_pos _
  nlinarith only [hk, Nat.mul_le_mul_left a hl₁]

end Erdos1162

/-- info: 'Erdos1162.bounded_perfect_product_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_perfect_product_rank_le
