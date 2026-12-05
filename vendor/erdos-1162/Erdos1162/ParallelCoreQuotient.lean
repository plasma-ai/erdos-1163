module

public import Erdos1162.SubdirectSimpleCoordinates

/-!
# Quotient images of subdirect products by local normal subgroups

For surjective homomorphisms `f i : A → F i` and normal subgroups `N i ⊴ F i`, `QuotientImage f N`
projects onto every local quotient `F i ⧸ N i`. If the maps are jointly faithful,
`kernel_commutative` makes the kernel of `quotientProjection` abelian when every `N i` is abelian.
If each `N i` embeds subdirectly in a product of at most `B` centerless simple groups of order at
most `B`, `kernel_rank_of_simple_coordinates` bounds the kernel rank by
`2B(⌊log₂(B+1)⌋+2)(⌊log₂(|I|+2)⌋+1)`.
-/

@[expose] public section

namespace Erdos1162.ParallelCoreQuotient

section Image


variable {A I : Type} [Group A] {F : I → Type} [∀ i, Group (F i)]
  (f : ∀ i, A →* F i) (N : ∀ i, Subgroup (F i)) [∀ i, (N i).Normal]

/-- Project each actual coordinate through the selected normal subgroup. -/
def quotientMap : A →* ((i : I) → F i ⧸ N i) :=
  MonoidHom.pi fun i => (QuotientGroup.mk' (N i)).comp (f i)

/-- Keep the actual image and its coordinate correlations. -/
abbrev QuotientImage := (quotientMap f N).range

def quotientProjection : A →* QuotientImage f N := (quotientMap f N).rangeRestrict

theorem quotientProjection_surjective : Function.Surjective (quotientProjection f N) :=
  (quotientMap f N).rangeRestrict_surjective

/-- The quotient image remains a subdirect product of the local quotients. -/
def quotientCoordinate (i : I) : QuotientImage f N →* F i ⧸ N i :=
  (Pi.evalMonoidHom (fun j => F j ⧸ N j) i).comp (QuotientImage f N).subtype

theorem quotientCoordinate_surjective (hs : ∀ i, Function.Surjective (f i)) (i : I) :
    Function.Surjective (quotientCoordinate f N i) := by
  intro y
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (N i) y
  obtain ⟨a,ha⟩ := hs i b
  exact ⟨quotientProjection f N a,congrArg (QuotientGroup.mk' (N i)) ha⟩

theorem quotientCoordinate_joint_injective :
    Function.Injective (fun a i => quotientCoordinate f N i a) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact congrFun h i

theorem mem_quotientProjection_ker (a : A) :
    a ∈ (quotientProjection f N).ker ↔ ∀ i, f i a ∈ N i := by
  constructor
  · intro ha i
    have h := congrFun (congrArg Subtype.val (MonoidHom.mem_ker.mp ha)) i
    exact (QuotientGroup.eq_one_iff (f i a)).mp h
  · intro ha
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext i
    exact (QuotientGroup.eq_one_iff (f i a)).mpr (ha i)

/-- A kernel coordinate lies in the literal subgroup removed from that
coordinate. -/
def kernelCoordinate (i : I) : (quotientProjection f N).ker →* N i :=
  ((f i).comp (quotientProjection f N).ker.subtype).codRestrict (N i)
    fun x => (mem_quotientProjection_ker f N x.val).mp x.property i

theorem kernelCoordinate_joint_injective (hf : Function.Injective (fun a i => f i a)) :
    Function.Injective (fun a i => kernelCoordinate f N i a) := by
  intro a b h
  apply Subtype.ext
  apply hf
  funext i
  exact congrArg Subtype.val (congrFun h i)

/-- Each kernel coordinate image is normal in the selected local subgroup. -/
theorem kernelCoordinate_range_normal (hs : ∀ i, Function.Surjective (f i)) (i : I) :
    (kernelCoordinate f N i).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ c
  obtain ⟨a,ha⟩ := hs i c.val
  let z : (quotientProjection f N).ker :=
    ⟨a*x.val*a⁻¹, (inferInstance : (quotientProjection f N).ker.Normal).conj_mem x.val x.property a⟩
  refine ⟨z,?_⟩
  apply Subtype.ext
  change f i (a*x.val*a⁻¹) = c.val*f i x.val*c.val⁻¹
  rw [map_mul,map_mul,map_inv,ha]

/-- An abelian parallel step has an abelian kernel on the actual image. -/
theorem kernel_commutative (hf : Function.Injective (fun a i => f i a))
    (hcomm : ∀ i, IsMulCommutative (N i)) : IsMulCommutative (quotientProjection f N).ker := by
  apply IsMulCommutative.of_comm
  intro a b
  apply kernelCoordinate_joint_injective f N hf
  funext i
  let : IsMulCommutative (N i) := hcomm i
  change kernelCoordinate f N i (a*b) = kernelCoordinate f N i (b*a)
  rw [map_mul,map_mul,mul_comm']


/-- When each removed local normal group has at most B simple coordinates,
the rank cost of the literal kernel is logarithmic in the orbit count. -/
theorem kernel_rank_of_simple_coordinates [Finite A] [Fintype I]
    (hs : ∀ i, Function.Surjective (f i)) (hf : Function.Injective (fun a i => f i a))
    (J : I → Type) [∀ i, Fintype (J i)] (S : (i : I) → J i → Type)
    [∀ i j, Group (S i j)] [∀ i j, Finite (S i j)] [∀ i j, IsSimpleGroup (S i j)]
    (hZ : ∀ i j, IsCenterless (S i j))
    (p : ∀ i j, N i →* S i j) (hp : ∀ i j, Function.Surjective (p i j))
    (hi : ∀ i, Function.Injective (fun x j => p i j x))
    (B : ℕ) (hc : ∀ i, Nat.card (J i) ≤ B) (hsize : ∀ i j, Nat.card (S i j) ≤ B) :
    Group.rank (quotientProjection f N).ker ≤
      2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (Nat.card I+2)+1) := by
  classical
  let g (j : Σ i, J i) := (p j.1 j.2).comp (kernelCoordinate f N j.1)
  apply subdirect_simple_layer_rank_le (fun j : Σ i, J i => S j.1 j.2)
    (fun j => hZ j.1 j.2) g _ _ B (Nat.card I) _ (fun j => hsize j.1 j.2)
  · intro x y h
    apply kernelCoordinate_joint_injective f N hf
    funext i
    apply hi i
    funext j
    exact congrFun h ⟨i,j⟩
  · intro j
    have hn : (g j).range.Normal := by
      rw [show (g j).range = (kernelCoordinate f N j.1).range.map (p j.1 j.2) from MonoidHom.range_comp _ _]
      exact (kernelCoordinate_range_normal f N hs j.1).map _ (hp j.1 j.2)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (g j).range with h | h
    · exact Or.inr fun x => Subgroup.mem_bot.mp (h ▸ (show g j x ∈ (g j).range from ⟨x,rfl⟩))
    · exact Or.inl (MonoidHom.range_eq_top.mp h)
  · rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]

end Image
end Erdos1162.ParallelCoreQuotient

/-- info: 'Erdos1162.ParallelCoreQuotient.kernel_rank_of_simple_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ParallelCoreQuotient.kernel_rank_of_simple_coordinates
