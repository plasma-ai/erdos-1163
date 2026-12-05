module

public import Erdos1162.NumberedGroup
public import Erdos1162.WreathProductAction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.ZMod.Defs

/-!
# The group preserving three pairs

The cyclic group `C₂` of order two is `Multiplicative (ZMod 2)`, with identity `1` and nonidentity
element `z = ofAdd 1`; `Multiplicative.toAdd` and `Multiplicative.ofAdd` identify it with the
additive group of `𝔽₂`. It is a finite cyclic commutative group with decidable equality.

The six points `C₂ × Fin 3` are partitioned into the three pairs `C₂ × {i}`. The permutations
mapping pairs to pairs form the group `W = pairPartitionStabilizer`. The imprimitive action of the
wreath product `C₂ ≀ S₃ = W(C₂, S₃, Fin 3)`, with `C₂` acting on itself by multiplication, maps it
isomorphically onto `W`: its base group interchanges the points within the pairs independently,
and its block projection permutes the pairs.

The wreath product `C₂ ≀ S₃` is isomorphic to `S₄ × C₂`. Its base `C₂³ = 𝔽₂³` is the direct sum of
the constant vectors and the plane of coordinate sum zero, both invariant under permutations of the
coordinates, and `(b, σ)` permutes the four vectors of the plane by the affine map
`v ↦ p(b) + σ v`, where `p` projects along the constant vectors. Numbering the plane gives the first
component of the isomorphism, and the parity `∏ᵢ bᵢ` of the interchanges gives the second. The
simultaneous interchange within all three pairs is central and maps onto the second factor.
-/

@[expose] public section

open MulAction

local notation "C₂" => Multiplicative (ZMod 2)

namespace Erdos1162

/-- Every element of `C₂` is `1` or `z = ofAdd 1`. -/
theorem eq_one_or_eq_ofAdd_one : ∀ c : C₂, c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  decide +kernel

/-- The element `z = ofAdd 1` of `C₂` is not the identity. -/
theorem ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : C₂) ≠ 1 := by
  decide +kernel

/-- In `C₂`, `s³ = s`. -/
private theorem pow_three_eq_self : ∀ s : C₂, s ^ 3 = s := by
  decide +kernel

/-- In `C₂`, `s * s³ = 1`. -/
private theorem mul_pow_three_eq_one : ∀ s : C₂, s * s ^ 3 = 1 := by
  decide +kernel

/-- In `C₂`, `s * s = 1`. -/
private theorem mul_self_eq_one : ∀ s : C₂, s * s = 1 := by
  decide +kernel

/-- In `C₂`, two different elements differ by any nonidentity element. -/
private theorem eq_mul_of_ne : ∀ a b c : C₂, c ≠ 1 → a ≠ b → a = b * c := by
  decide +kernel

namespace WreathProduct

/-- An element `(b, 1)` of the base group acts on each block separately: it sends `(y, i)` to
`(b i • y, i)`. -/
theorem toPerm_inl_apply {B Q I Y : Type*} [Group B] [Group Q] [MulAction Q I] [MulAction B Y]
    (b : I → B) (x : Y × I) : toPerm B Q I Y (SemidirectProduct.inl b) x = (b x.2 • x.1, x.2) := by
  simp [smul_def]

variable {B Q I : Type*} [CommGroup B] [Group Q] [MulAction Q I] [Fintype I]

/-- The product `∏ᵢ bᵢ` of the base coordinates of `(b, q)`, a homomorphism `W(B, Q, I) →* B` for a
commutative group `B` and a finite set `I`. For `B = C₂` it is the parity of the interchanges. -/
def coordinateProduct : WreathProduct B Q I →* B where
  toFun w := ∏ i, w.left i
  map_one' := by simp
  map_mul' w v := by
    simp only [mul_left_apply, Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv (MulAction.toPerm w.right⁻¹) _ _ fun _ => rfl

/-- The product of the base coordinates of `(b, q)` is `∏ᵢ bᵢ`. -/
@[simp]
theorem coordinateProduct_apply (w : WreathProduct B Q I) :
    coordinateProduct w = ∏ i, w.left i :=
  rfl

end WreathProduct

section Plane

/-- The plane of coordinate sum zero in `𝔽₂³`, written multiplicatively: the vectors of `C₂³` whose
coordinates multiply to `1`. -/
def sumZeroPlane : Set (Fin 3 → C₂) :=
  {v | ∏ i, v i = 1}

/-- A vector lies in the plane exactly when its coordinates multiply to `1`. -/
theorem mem_sumZeroPlane {v : Fin 3 → C₂} : v ∈ sumZeroPlane ↔ ∏ i, v i = 1 :=
  Iff.rfl

/-- Membership in the plane is decidable. -/
instance decidableMemSumZeroPlane : DecidablePred (· ∈ sumZeroPlane) :=
  fun v => inferInstanceAs (Decidable (∏ i, v i = 1))

/-- The projection of `𝔽₂³` onto the plane along the constant vectors: `v ↦ v + (∑ᵢ vᵢ)(1, 1, 1)`,
written multiplicatively. -/
def toSumZeroPlane (v : Fin 3 → C₂) : sumZeroPlane :=
  ⟨v * fun _ => ∏ i, v i, by
    rw [mem_sumZeroPlane]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact mul_pow_three_eq_one _⟩

/-- The projection onto the plane sends `v` to `v (∏ᵢ vᵢ, ∏ᵢ vᵢ, ∏ᵢ vᵢ)`. -/
theorem coe_toSumZeroPlane (v : Fin 3 → C₂) :
    (toSumZeroPlane v : Fin 3 → C₂) = v * fun _ => ∏ i, v i :=
  rfl

/-- The projection onto the plane fixes the vectors of the plane. -/
theorem toSumZeroPlane_coe (v : sumZeroPlane) : toSumZeroPlane v = v := by
  refine Subtype.ext ?_
  rw [coe_toSumZeroPlane, mem_sumZeroPlane.mp v.2]
  exact mul_one _

/-- The projection onto the plane is unchanged by adding a constant vector. -/
theorem toSumZeroPlane_mul_const (v : Fin 3 → C₂) (c : C₂) :
    toSumZeroPlane (v * fun _ => c) = toSumZeroPlane v := by
  refine Subtype.ext (funext fun j => ?_)
  simp only [coe_toSumZeroPlane, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_mul_mul_comm, mul_pow_three_eq_one, mul_one]

/-- `𝔽₂³` is the direct sum of the plane and the constant vectors: every vector is, in exactly one
way, the sum of a vector of the plane and a constant vector. -/
theorem existsUnique_sumZeroPlane_mul_const (v : Fin 3 → C₂) :
    ∃! p : sumZeroPlane × C₂, (p.1 : Fin 3 → C₂) * (fun _ => p.2) = v := by
  refine ⟨(toSumZeroPlane v, ∏ i, v i), funext fun j => ?_, fun ⟨p, c⟩ h => ?_⟩
  · simp only [coe_toSumZeroPlane, Pi.mul_apply, mul_assoc, mul_self_eq_one, mul_one]
  · have hc : c = ∏ i, v i := by
      rw [← h]
      simp only [Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mem_sumZeroPlane.mp p.2, one_mul, pow_three_eq_self]
    refine Prod.ext ?_ hc
    change p = toSumZeroPlane v
    rw [← h, toSumZeroPlane_mul_const, toSumZeroPlane_coe]

/-- The plane is invariant under permutations of the three coordinates. -/
theorem comp_mem_sumZeroPlane_iff (σ : Equiv.Perm (Fin 3)) {v : Fin 3 → C₂} :
    v ∘ σ ∈ sumZeroPlane ↔ v ∈ sumZeroPlane := by
  simp only [mem_sumZeroPlane, Function.comp_apply, Equiv.prod_comp]

/-- The affine action of `C₂ ≀ S₃` on the four vectors of the plane: `(b, σ)` sends `v` to the
projection of `b + σ v`, where `(σ v)_j = v_{σ⁻¹ j}`. -/
instance mulActionSumZeroPlane :
    MulAction (WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) sumZeroPlane where
  smul w v := toSumZeroPlane fun j => w.left j * (v : Fin 3 → C₂) (w.right⁻¹ • j)
  one_smul v := by
    change toSumZeroPlane (fun j => 1 * (v : Fin 3 → C₂) (1⁻¹ • j)) = v
    simp only [one_mul, inv_one, one_smul]
    exact toSumZeroPlane_coe v
  mul_smul w w' v := by
    change toSumZeroPlane _ = toSumZeroPlane fun j =>
      w.left j * (toSumZeroPlane fun k => w'.left k * (v : Fin 3 → C₂) (w'.right⁻¹ • k) :
        Fin 3 → C₂) (w.right⁻¹ • j)
    simp only [coe_toSumZeroPlane, Pi.mul_apply]
    rw [show (fun j => w.left j * (w'.left (w.right⁻¹ • j) *
        (v : Fin 3 → C₂) (w'.right⁻¹ • w.right⁻¹ • j) *
          ∏ i, w'.left i * (v : Fin 3 → C₂) (w'.right⁻¹ • i))) =
        (fun j => w.left j * (w'.left (w.right⁻¹ • j) *
          (v : Fin 3 → C₂) (w'.right⁻¹ • w.right⁻¹ • j))) *
          fun _ => ∏ i, w'.left i * (v : Fin 3 → C₂) (w'.right⁻¹ • i) from
        funext fun j => (mul_assoc _ _ _).symm, toSumZeroPlane_mul_const]
    congr 1
    funext j
    simp only [WreathProduct.mul_left_apply, SemidirectProduct.mul_right, mul_inv_rev, mul_smul,
      mul_assoc]

/-- `(b, σ)` sends a vector `v` of the plane to the projection of `b + σ v`. -/
theorem smul_sumZeroPlane_def (w : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3))
    (v : sumZeroPlane) :
    w • v = toSumZeroPlane fun j => w.left j * (v : Fin 3 → C₂) (w.right⁻¹ • j) :=
  rfl

/-- A numbering of the four vectors of the plane. -/
noncomputable def sumZeroPlaneEquivFin : sumZeroPlane ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by decide +kernel)

end Plane

section Isomorphism

/-- The homomorphism `C₂ ≀ S₃ →* S₄ × C₂`: its first component is the affine action on the four
numbered vectors of the plane, its second the parity `∏ᵢ bᵢ` of the interchanges. -/
noncomputable def wreathToPermFourProd :
    WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3) →* Equiv.Perm (Fin 4) × C₂ :=
  (numberedPermHom _ sumZeroPlaneEquivFin).prod WreathProduct.coordinateProduct

/-- The homomorphism `C₂ ≀ S₃ →* S₄ × C₂` is injective: an element acting trivially on the plane
with even parity has trivial base coordinates, and a permutation of the coordinates fixing every
vector of the plane is trivial. -/
theorem wreathToPermFourProd_injective : Function.Injective wreathToPermFourProd := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have h₁ : numberedPermHom _ sumZeroPlaneEquivFin w = 1 := congrArg Prod.fst hw
  have h₂ : ∏ i, w.left i = 1 := congrArg Prod.snd hw
  have hfix (v : sumZeroPlane) : w • v = v := by
    have hv := congrArg (fun p : Equiv.Perm (Fin 4) => p (sumZeroPlaneEquivFin v)) h₁
    simp only [numberedPermHom_apply, Equiv.Perm.coe_one, id_eq] at hv
    exact sumZeroPlaneEquivFin.injective hv
  have hleft : w.left = 1 := by
    have h := congrArg Subtype.val (hfix ⟨1, by simp [mem_sumZeroPlane]⟩)
    rw [smul_sumZeroPlane_def, coe_toSumZeroPlane] at h
    simp only [Pi.one_apply, mul_one, h₂] at h
    funext j
    simpa using congrFun h j
  have hright : w.right = 1 := by
    have hfix' (v : sumZeroPlane) (j : Fin 3) :
        (v : Fin 3 → C₂) (w.right⁻¹ j) = (v : Fin 3 → C₂) j := by
      have h := congrFun (congrArg Subtype.val (hfix v)) j
      rw [smul_sumZeroPlane_def, coe_toSumZeroPlane] at h
      have hprod : ∏ i, (v : Fin 3 → C₂) (w.right⁻¹ i) = 1 :=
        (Fintype.prod_equiv w.right⁻¹ _ _ fun _ => rfl).trans (mem_sumZeroPlane.mp v.2)
      simpa only [hleft, Pi.one_apply, one_mul, Equiv.Perm.smul_def, Pi.mul_apply, hprod,
        mul_one] using h
    rw [← inv_eq_one]
    refine Equiv.ext fun i => ?_
    rw [Equiv.Perm.one_apply]
    have hmem : (fun j => if j = i then 1 else Multiplicative.ofAdd 1 : Fin 3 → C₂) ∈
        sumZeroPlane := by
      rw [mem_sumZeroPlane]
      revert i
      decide +kernel
    have h : (if w.right⁻¹ i = i then (1 : C₂) else Multiplicative.ofAdd 1) =
        if i = i then 1 else Multiplicative.ofAdd 1 :=
      hfix' ⟨_, hmem⟩ i
    rw [ite_eq_left rfl] at h
    by_contra hi
    rw [ite_eq_right hi] at h
    exact ofAdd_one_ne_one h
  exact WreathProduct.ext (fun j => congrFun hleft j) hright

/-- The wreath product `C₂ ≀ S₃` has `48` elements. -/
private theorem card_wreathProduct_three_pairs :
    Nat.card (WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) = 48 := by
  rw [WreathProduct.card, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card]
  rfl

/-- The isomorphism `C₂ ≀ S₃ ≃* S₄ × C₂`: the affine action on the four numbered vectors of the
plane of coordinate sum zero, and the parity `∏ᵢ bᵢ` of the interchanges. -/
noncomputable def wreathEquivPermFourProd :
    WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3) ≃* Equiv.Perm (Fin 4) × C₂ :=
  MulEquiv.ofBijective wreathToPermFourProd
    (wreathToPermFourProd_injective.bijective_of_nat_card_le (by
      rw [card_wreathProduct_three_pairs, Nat.card_prod, Nat.card_perm, Nat.card_fin,
        Nat.card_eq_fintype_card]
      rfl))

/-- The isomorphism `C₂ ≀ S₃ ≃* S₄ × C₂` is the homomorphism `wreathToPermFourProd`. -/
@[simp]
theorem wreathEquivPermFourProd_apply (w : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) :
    wreathEquivPermFourProd w = wreathToPermFourProd w :=
  rfl

/-- The second component of the isomorphism `C₂ ≀ S₃ ≃* S₄ × C₂` is the parity `∏ᵢ bᵢ` of the
interchanges. -/
@[simp]
theorem snd_wreathEquivPermFourProd_apply (w : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) :
    (wreathEquivPermFourProd w).2 = ∏ i, w.left i :=
  rfl

/-- The simultaneous interchange within all three pairs: the element of the base group of
`C₂ ≀ S₃` with every coordinate `z`. -/
def simultaneousInterchange : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3) :=
  SemidirectProduct.inl fun _ => Multiplicative.ofAdd 1

/-- The simultaneous interchange is central. -/
theorem simultaneousInterchange_mem_center : simultaneousInterchange ∈ Subgroup.center
    (WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) := by
  rw [Subgroup.mem_center_iff]
  intro w
  refine WreathProduct.ext (fun j => ?_) ?_
  · simp only [simultaneousInterchange, WreathProduct.mul_left_apply, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, inv_one, one_smul, mul_comm]
  · simp only [simultaneousInterchange, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      mul_one, one_mul]

/-- The subgroup generated by the simultaneous interchange is central. -/
theorem zpowers_simultaneousInterchange_le_center :
    Subgroup.zpowers simultaneousInterchange ≤
      Subgroup.center (WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) :=
  Subgroup.zpowers_le.mpr simultaneousInterchange_mem_center

/-- The isomorphism `C₂ ≀ S₃ ≃* S₄ × C₂` sends the simultaneous interchange to `(1, z)`. -/
theorem wreathEquivPermFourProd_simultaneousInterchange :
    wreathEquivPermFourProd simultaneousInterchange = (1, Multiplicative.ofAdd 1) := by
  refine Prod.ext ?_ ?_
  · refine Equiv.ext fun i => ?_
    obtain ⟨v, rfl⟩ := sumZeroPlaneEquivFin.surjective i
    change numberedPermHom _ sumZeroPlaneEquivFin simultaneousInterchange _ = _
    rw [numberedPermHom_apply, Equiv.Perm.coe_one, id_eq, smul_sumZeroPlane_def]
    congr 1
    simp only [simultaneousInterchange, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      inv_one, one_smul]
    rw [show (fun j => Multiplicative.ofAdd (1 : ZMod 2) * (v : Fin 3 → C₂) j) =
        (v : Fin 3 → C₂) * fun _ => Multiplicative.ofAdd 1 from funext fun j => mul_comm _ _,
      toSumZeroPlane_mul_const, toSumZeroPlane_coe]
  · simp only [snd_wreathEquivPermFourProd_apply, simultaneousInterchange,
      SemidirectProduct.left_inl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_three_eq_self _

/-- The isomorphism `C₂ ≀ S₃ ≃* S₄ × C₂` maps the subgroup generated by the simultaneous interchange
onto the second factor `1 × C₂`. -/
theorem map_zpowers_simultaneousInterchange :
    (Subgroup.zpowers simultaneousInterchange).map
        (wreathEquivPermFourProd : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3) →*
          Equiv.Perm (Fin 4) × C₂) =
      (MonoidHom.inr (Equiv.Perm (Fin 4)) C₂).range := by
  rw [MonoidHom.map_zpowers, MonoidHom.coe_ofClass,
    wreathEquivPermFourProd_simultaneousInterchange]
  refine le_antisymm (Subgroup.zpowers_le.mpr ⟨_, rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  rcases eq_one_or_eq_ofAdd_one c with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

end Isomorphism

section Stabilizer

/-- The group `W` of permutations of the six points `C₂ × Fin 3` preserving the partition into the
three pairs `C₂ × {i}`, allowing permutations of the pairs: the permutations `π` for which some
`σ ∈ S₃` maps the pair of every point `x` to the pair of `π x`. -/
def pairPartitionStabilizer : Subgroup (Equiv.Perm (C₂ × Fin 3)) where
  carrier := {π | ∃ σ : Equiv.Perm (Fin 3), ∀ x, (π x).2 = σ x.2}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := by
    rintro π π' ⟨σ, hσ⟩ ⟨σ', hσ'⟩
    exact ⟨σ * σ', fun x => by simp only [Equiv.Perm.mul_apply, hσ, hσ']⟩
  inv_mem' := by
    rintro π ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun x => ?_⟩
    rw [Equiv.Perm.eq_inv_iff_eq, ← hσ, ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]

/-- A permutation of the six points lies in `W` exactly when some `σ ∈ S₃` maps the pair of every
point `x` to the pair of `π x`. -/
theorem mem_pairPartitionStabilizer {π : Equiv.Perm (C₂ × Fin 3)} :
    π ∈ pairPartitionStabilizer ↔ ∃ σ : Equiv.Perm (Fin 3), ∀ x, (π x).2 = σ x.2 :=
  Iff.rfl

/-- The imprimitive action of `C₂ ≀ S₃` on the six points has image `W`: numbering the pairs and
naming the two points of each pair by `C₂` identifies `W` with `C₂ ≀ S₃`. -/
theorem range_toPerm_eq_pairPartitionStabilizer :
    (WreathProduct.toPerm C₂ (Equiv.Perm (Fin 3)) (Fin 3) C₂).range = pairPartitionStabilizer := by
  ext π
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.right, fun x => rfl⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨fun j => (π (1, σ⁻¹ j)).1, σ⟩, Equiv.ext fun x => ?_⟩
    obtain ⟨c, i⟩ := x
    refine Prod.ext ?_ (hσ (c, i)).symm
    change (π (1, σ⁻¹ (σ i))).1 * c = (π (c, i)).1
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    by_cases hc : c = 1
    · rw [hc, mul_one]
    · have hne : (π (c, i)).1 ≠ (π (1, i)).1 := fun h => hc (congrArg Prod.fst
        (π.injective (Prod.ext h ((hσ (c, i)).trans (hσ (1, i)).symm))))
      exact (eq_mul_of_ne _ _ _ hc hne).symm

/-- The identification `C₂ ≀ S₃ ≃* W` given by the imprimitive action on the six points. -/
noncomputable def wreathEquivPairPartitionStabilizer :
    WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3) ≃* pairPartitionStabilizer :=
  (MonoidHom.ofInjective WreathProduct.toPerm_injective).trans
    (MulEquiv.subgroupCongr range_toPerm_eq_pairPartitionStabilizer)

/-- The identification `C₂ ≀ S₃ ≃* W` sends `w` to the permutation `x ↦ w • x` of the six
points. -/
@[simp]
theorem coe_wreathEquivPairPartitionStabilizer_apply
    (w : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) :
    (wreathEquivPairPartitionStabilizer w : Equiv.Perm (C₂ × Fin 3)) =
      WreathProduct.toPerm C₂ (Equiv.Perm (Fin 3)) (Fin 3) C₂ w :=
  rfl

/-- The group `W` preserving three pairs is isomorphic to `S₄ × C₂`. -/
noncomputable def pairPartitionStabilizerEquiv :
    pairPartitionStabilizer ≃* Equiv.Perm (Fin 4) × C₂ :=
  wreathEquivPairPartitionStabilizer.symm.trans wreathEquivPermFourProd

/-- The isomorphism `W ≃* S₄ × C₂` sends the action of `w ∈ C₂ ≀ S₃` to the image of `w` under
`C₂ ≀ S₃ ≃* S₄ × C₂`. -/
@[simp]
theorem pairPartitionStabilizerEquiv_wreathEquivPairPartitionStabilizer
    (w : WreathProduct C₂ (Equiv.Perm (Fin 3)) (Fin 3)) :
    pairPartitionStabilizerEquiv (wreathEquivPairPartitionStabilizer w) =
      wreathEquivPermFourProd w := by
  simp [pairPartitionStabilizerEquiv]

end Stabilizer

end Erdos1162
