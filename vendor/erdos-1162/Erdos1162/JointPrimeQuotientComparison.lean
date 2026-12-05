module

public import Erdos1162.ExteriorKernelCharacterBudget
import all Erdos1162.JointCharacterBudget

/-!
# Shared character cost for coprime successive quotients

For positive coprime integers `p` and `r`, the product of the `ZMod p` and `ZMod r` character counts
of `F ≤ S_b` has cube at most `3^b`. Suppose `U → R → Q` are surjections with commutative kernels,
and each invariant kernel quotient is separated by conjugates of at most `t` characters to `ZMod p`
and `ZMod r`, respectively. Then `quotient_maps_le_of_joint_coprime_character_bounds` bounds the
orbit quotient map count to `U` by `C·2^{(8/15)tb}` times the count to `Q`, uniformly over
`J ≤ S_b`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

local instance finitePrimeJointHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- Characters of coprime orders share one abelianization bound. -/
theorem coprime_exterior_character_count_cube_le {b p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hcop : p.Coprime r)
    (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod p)) * Nat.card (F →* Multiplicative (ZMod r)))^3 ≤ 3^b := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let T := Multiplicative (ZMod p) × Multiplicative (ZMod r)
  let : IsCyclic T := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    simpa only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] using hcop⟩
  let f : (F →* Multiplicative (ZMod p)) × (F →* Multiplicative (ZMod r)) → (F →* T) :=
    fun χ => χ.1.prod χ.2
  have hf : Function.Injective f := by
    intro χ ψ he
    exact Prod.ext
      (MonoidHom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun he x))
      (MonoidHom.ext fun x => congrArg Prod.snd (DFunLike.congr_fun he x))
  have h := (Nat.card_le_card_of_injective f hf).trans
    ((Nat.card_congr (Abelianization.lift : (F →* T) ≃ (Abelianization F →* T))).le.trans
      card_hom_to_cyclic_le)
  rw [Nat.card_prod] at h
  exact (Nat.pow_le_pow_left h 3).trans (by
    simpa only [Nat.card_fin] using
      card_abelianization_pow_three_le_three_pow (G := F) (Y := Fin b))

/-- The two character maxima over bounded-index subgroups can be charged
jointly to the characters of their common intersection. -/
theorem exists_bounded_index_coprime_character_budget {b p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hcop : p.Coprime r) (J : Subgroup (Perm (Fin b))) (d : ℕ) (hd : 1 ≤ d) :
    ∃ Mp Mr Ap Ar : ℕ,
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ Mp ∧
        Nat.card (F →* Multiplicative (ZMod r)) ≤ Mr) ∧
      Mp ≤ p^d*Ap ∧ Mr ≤ r^d*Ar ∧ (Ap*Ar)^3 ≤ 3^b := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let j : P := ⟨J,le_rfl,by simpa using hd⟩
  have hne : (Finset.univ : Finset P).Nonempty := ⟨j,Finset.mem_univ j⟩
  let chars (l : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod l))
  obtain ⟨Fp,_,hFp⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars p F.val) hne
  obtain ⟨Fr,_,hFr⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars r F.val) hne
  let F := Fp.val ⊓ Fr.val
  have hip : F.relIndex Fp.val ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right Fp.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans Fr.property.2
  have hir : F.relIndex Fr.val ≤ d := by
    rw [Subgroup.inf_relIndex_right]
    exact (Subgroup.relIndex_le_of_le_right Fr.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans Fp.property.2
  have cap (l : ℕ) (hl : 0 < l) (S : P) (hle : F ≤ S.val) (hi : F.relIndex S.val ≤ d) :
      chars l S.val ≤ l^d*chars l F := by
    let : NeZero l := ⟨hl.ne'⟩
    apply (card_hom_le_card_relative_restriction_mul (T := Multiplicative (ZMod l)) hle).trans
    simp only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    rw [mul_comm (l^d)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl hi)
  refine ⟨chars p Fp.val,chars r Fr.val,chars p F,chars r F,?_,
    cap p hp Fp inf_le_left hip,cap r hr Fr inf_le_right hir,
    coprime_exterior_character_count_cube_le hp hr hcop F⟩
  intro K hle hindex
  let k : P := ⟨K,hle,hindex⟩
  exact ⟨hFp k (Finset.mem_univ k),hFr k (Finset.mem_univ k)⟩

/-- Padding with trivial characters preserves separation of every kernel quotient. -/
theorem OrbitFibre.SeparatesKernelQuotients.mono {U Q C : Type} [Group U] [Group Q] [Group C]
    {π : U →* Q} {t T : ℕ} (h : OrbitFibre.SeparatesKernelQuotients π C t) (ht : t ≤ T) :
    OrbitFibre.SeparatesKernelQuotients π C T := by
  classical
  intro I
  obtain ⟨χ,hχ,hsep⟩ := h I
  let e : Fin t ↪ Fin T := Fin.castLEEmb ht
  let ψ := Function.extend e χ (fun _ => 1)
  refine ⟨ψ,?_,?_⟩
  · intro j x hx
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := hj
      rw [show ψ (e k) = χ k from e.injective.extend_apply χ (fun _ => 1) k]
      exact hχ k hx
    · rw [show ψ j = 1 from Function.extend_apply' χ (fun _ => 1) j hj]
      exact MonoidHom.mem_ker.mpr rfl
  · intro x hx
    apply hsep x
    intro u j
    simpa only [ψ,e.injective.extend_apply] using hx u (e j)

/-- Two actual successive quotients with coprime elementary character
orders pay a shared exterior character cost. -/
theorem quotient_maps_le_of_joint_coprime_character_bounds {U R Q : Type}
    [Group U] [Group R] [Group Q] [Finite U] [Finite R] [Finite Q]
    (π : U →* R) (hπ : Function.Surjective π) [IsMulCommutative π.ker]
    (q : R →* Q) (hq : Function.Surjective q) [IsMulCommutative q.ker]
    {p r tp tr t : ℕ} (hp : 0 < p) (hr : 0 < r) (hcop : p.Coprime r)
    (hpsep : OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) tp)
    (hrsep : OrbitFibre.SeparatesKernelQuotients q (Multiplicative (ZMod r)) tr)
    (htp : tp ≤ t) (htr : tr ≤ t) :
    ∃ C : ℕ, ∀ b (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (C:ℝ)*(2:ℝ)^((8/15:ℝ)*t*b)*Nat.card (OrbitQuotientMap J Q) := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let d := Nat.card U
  let Dp := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let Dr := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank Q
  let C := (Dp*Dr)*(p^d*r^d)^t
  have hd : 1 ≤ d := Nat.card_pos
  have hR : Nat.card R ≤ d := Nat.card_le_card_of_surjective π hπ
  have hQ : Nat.card Q ≤ d := (Nat.card_le_card_of_surjective q hq).trans hR
  refine ⟨C,fun b J => ?_⟩
  obtain ⟨Mp,Mr,Ap,Ar,hcaps,hMp,hMr,hjoint⟩ :=
    exists_bounded_index_coprime_character_budget hp hr hcop J d hd
  have hprime : Nat.card (OrbitQuotientMap J U) ≤
      Dp*Mp^t*Nat.card (OrbitQuotientMap J R) :=
    quotient_maps_le_of_exterior_character_bound π hπ J (hpsep.mono htp) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcaps _ hle (hi.trans hR)).1)
  have hsecond : Nat.card (OrbitQuotientMap J R) ≤
      Dr*Mr^t*Nat.card (OrbitQuotientMap J Q) :=
    quotient_maps_le_of_exterior_character_bound q hq J (hrsep.mono htr) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcaps _ hle (hi.trans hQ)).2)
  have hM : Mp*Mr ≤ (p^d*r^d)*(Ap*Ar) := (Nat.mul_le_mul hMp hMr).trans_eq (by ring)
  have hn : Nat.card (OrbitQuotientMap J U) ≤ C*(Ap*Ar)^t*Nat.card (OrbitQuotientMap J Q) := by
    calc
      _ ≤ Dp*Mp^t*(Dr*Mr^t*Nat.card (OrbitQuotientMap J Q)) :=
        hprime.trans (Nat.mul_le_mul_left _ hsecond)
      _ = (Dp*Dr)*(Mp*Mr)^t*Nat.card (OrbitQuotientMap J Q) := by rw [mul_pow]; ring
      _ ≤ (Dp*Dr)*((p^d*r^d)*(Ap*Ar))^t*Nat.card (OrbitQuotientMap J Q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM t))
      _ = _ := by rw [mul_pow]; dsimp only [C]; ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (C:ℝ)*((Ap*Ar:ℕ):ℝ)^t*Nat.card (OrbitQuotientMap J Q) := by exact_mod_cast hn
  have hj : ((Ap*Ar:ℕ):ℝ)^t ≤ (2:ℝ)^((8/15:ℝ)*t*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^t :=
        pow_le_pow_left₀ (by positivity)
          (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) t
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring
  exact hreal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity))

/-- info: 'Erdos1162.quotient_maps_le_of_joint_coprime_character_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotient_maps_le_of_joint_coprime_character_bounds

end Erdos1162
