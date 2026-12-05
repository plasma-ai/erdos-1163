module

public import Erdos1162.CenterlessSimpleProduct
public import Erdos1162.PerfectProductRank

/-!
# Subdirect products of centerless simple coordinates

If a finite group `F` embeds in `∏ i, S i` through coordinate maps that are each surjective or
trivial, with every `S i` simple and centerless, then `F` is isomorphic to the product of the `S i`
over a subset of the coordinates (`subdirect_simple_coordinates`). With at most `B * n` coordinates,
each of order at most `B`, this gives `rk(F) ≤ 2B (⌊log₂(B+1)⌋ + 2)(⌊log₂(n+2)⌋ + 1)`
(`subdirect_simple_layer_rank_le`).
-/

public section

namespace Erdos1162

universe u

local instance normalOfSubdirectCoordinateLabel {G : Type u} [Group G] (N : {K : Subgroup G // K.Normal}) :
    N.val.Normal := N.property

/-- Distinct nontrivial coordinate kernels select a subset of the original
simple factors. Different coordinates may carry nonisomorphic groups. -/
theorem subdirect_simple_coordinates {F I : Type u} [Group F] [Finite F]
    (S : I → Type u) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (hcenter : ∀ i, IsCenterless (S i))
    (p : ∀ i, F →* S i) (hinj : Function.Injective (fun x i => p i x))
    (hfull : ∀ i, Function.Surjective (p i) ∨ ∀ x, p i x = 1) :
    ∃ (J : Type u) (_ : Finite J) (j : J ↪ I), Nonempty (F ≃* (∀ k, S (j k))) := by
  classical
  let : Fintype {K : Subgroup F // K.Normal} := Fintype.ofFinite _
  let s : Finset {K : Subgroup F // K.Normal} := Finset.univ.filter
    fun K => ∃ i, Function.Surjective (p i) ∧ (p i).ker = K.val
  let idx (K : s) : I := ((Finset.mem_filter.mp K.property).2).choose
  have hidx (K : s) : Function.Surjective (p (idx K)) ∧ (p (idx K)).ker = K.val.val :=
    ((Finset.mem_filter.mp K.property).2).choose_spec
  have hidxinj : Function.Injective idx := by
    intro K L h
    exact Subtype.ext (Subtype.ext ((hidx K).2.symm.trans ((congrArg (fun i => (p i).ker) h).trans (hidx L).2)))
  let e (K : s) : (F ⧸ K.val.val) ≃* S (idx K) :=
    (QuotientGroup.quotientMulEquivOfEq (hidx K).2.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (p (idx K)) (hidx K).1)
  have hsimple : ∀ K ∈ s, IsSimpleGroup (F ⧸ K.val) :=
    fun K hK => (e ⟨K,hK⟩).isSimpleGroup
  have hZ : ∀ K ∈ s, IsCenterless (F ⧸ K.val) := by
    intro K hK
    refine isCenterless_iff.mpr fun x hx => ?_
    let f := e ⟨K,hK⟩
    apply f.injective
    rw [map_one]
    apply isCenterless_iff.mp (hcenter (idx ⟨K,hK⟩))
    intro y
    obtain ⟨z,rfl⟩ := f.surjective y
    exact (hx z).map f
  let ρ : F →* ((K : s) → F ⧸ K.val.val) :=
    MonoidHom.pi fun K : s => QuotientGroup.mk' K.val.val
  have : ∀ K : s, IsSimpleGroup (F ⧸ K.val.val) := fun K => hsimple K.val K.property
  have : ∀ K : s, IsCenterless (F ⧸ K.val.val) := fun K => hZ K.val K.property
  have hρsurj : Function.Surjective ρ :=
    pi_mk'_surjective (K := fun K : s => K.val.val) fun _ _ h => Subtype.ext (Subtype.ext h)
  have hρinj : Function.Injective ρ := by
    apply ρ.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    apply hinj
    funext i
    change p i x = p i 1
    rw [map_one]
    rcases hfull i with hi | htriv
    · let K : {N : Subgroup F // N.Normal} := ⟨(p i).ker,inferInstance⟩
      have hK : K ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,rfl⟩
      have h := congrFun (show ρ x = 1 from hx) ⟨K,hK⟩
      exact (QuotientGroup.eq_one_iff x).mp (show (x : F ⧸ (p i).ker) = 1 from h)
    · exact htriv x
  exact ⟨s,inferInstance,⟨idx,hidxinj⟩,⟨(MulEquiv.ofBijective ρ ⟨hρinj,hρsurj⟩).trans
    (MulEquiv.piCongrRight e)⟩⟩

/-- The actual kernel uses at most the original number of simple coordinates,
so repeated or trivial coordinate projections do not increase its rank. -/
theorem subdirect_simple_layer_rank_le {F I : Type u} [Group F] [Finite F] [Finite I]
    (S : I → Type u) [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)]
    (hcenter : ∀ i, IsCenterless (S i))
    (p : ∀ i, F →* S i) (hinj : Function.Injective (fun x i => p i x))
    (hfull : ∀ i, Function.Surjective (p i) ∨ ∀ x, p i x = 1)
    (B n : ℕ) (hcount : Nat.card I ≤ B*n) (hsize : ∀ i, Nat.card (S i) ≤ B) :
    Group.rank F ≤ 2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (n+2)+1) := by
  obtain ⟨J,hJ,j,⟨e⟩⟩ := subdirect_simple_coordinates S hcenter p hinj hfull
  let : Finite J := hJ
  let (i : I) : Group.IsPerfect (S i) := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := commutator (S i)) with h | h
    · exfalso
      obtain ⟨x,hx⟩ := exists_ne (1 : S i)
      exact hx (isCenterless_iff.mp (hcenter i) x fun y =>
        ((commutator_eq_bot_iff _).mp h).is_comm.comm x y)
    · exact ⟨h⟩
  exact bounded_perfect_layer_rank_le (fun k => S (j k)) e B n
    ((Nat.card_le_card_of_injective j j.injective).trans hcount) (fun k => hsize (j k))

end Erdos1162

/-- info: 'Erdos1162.subdirect_simple_layer_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subdirect_simple_layer_rank_le
