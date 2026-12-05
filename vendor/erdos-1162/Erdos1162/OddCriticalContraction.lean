module

public import Erdos1162.OddCriticalProfileTransfer
public import Erdos1162.EvenCriticalPhysicalCount
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Contraction of odd critical profiles to even ones

Defines `oddProfileContraction`, a homomorphism from the action product of an odd critical profile
to that of its even replacement `oddProfileToEven p`, which sends each symmetric triple to a binary
pair through `oddCriticalTripleToPair`. Its kernel lies in every subgroup with full projections
(`oddProfileContraction_kernel_le`), so `card_odd_noncanonical_profile_product_le_even` bounds the
odd noncanonical profile products by the even ones.
-/

@[expose] public section

noncomputable section
namespace Erdos1162

variable {R : ℕ}

abbrev OddCriticalLocalGroup (i : Fin 6) := (profileBlock i).group

noncomputable def oddCriticalPairSignEquiv :
    OddCriticalLocalGroup 2 ≃* Multiplicative (Fin 1 → ZMod 2) :=
  MulEquiv.ofBijective (symmetricBlockSign 2) ⟨
    (MonoidHom.ker_eq_bot_iff _).mp (Subgroup.card_eq_one.mp cyclicBlockSign_card_ker),
    symmetricBlockSign_surjective 2⟩

noncomputable def oddCriticalTripleToPair : OddCriticalLocalGroup 4 →* OddCriticalLocalGroup 2 :=
  oddCriticalPairSignEquiv.symm.toMonoidHom.comp (symmetricBlockSign 3)

private theorem oddCriticalTripleToPair_sign (g : OddCriticalLocalGroup 4) :
    (profileBlock 2).quotient (oddCriticalTripleToPair g) = (profileBlock 4).quotient g :=
  oddCriticalPairSignEquiv.apply_symm_apply _

noncomputable def oddContractionCoord (p : ↥(profileFiber R true)) :
    (i : ProfileBlock false (oddProfileToEven p).val) →
      ProfileActionProduct p →* OddCriticalLocalGroup i.1
  | ⟨0,j⟩ => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨0,j⟩
  | ⟨1,j⟩ => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨1,j⟩
  | ⟨2,j⟩ => Fin.addCases (m := p.val.1.1.2) (n := p.val.2.toNat)
      (fun k => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨2,k⟩)
      (fun k => oddCriticalTripleToPair.comp (Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨4,k⟩)) j
  | ⟨3,j⟩ => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨3,j⟩
  | ⟨4,j⟩ => Fin.elim0 j
  | ⟨5,j⟩ => Fin.elim0 j

noncomputable def oddProfileContraction (p : ↥(profileFiber R true)) :
    ProfileActionProduct p →* ProfileActionProduct (oddProfileToEven p) :=
  MonoidHom.pi (oddContractionCoord p)

private theorem contraction_pair_left (p : ↥(profileFiber R true)) (g : ProfileActionProduct p)
    (k : Fin p.val.1.1.2) :
    oddProfileContraction p g ⟨2,k.castAdd p.val.2.toNat⟩ = g ⟨2,k⟩ := by
  change (Fin.addCases _ _ (k.castAdd p.val.2.toNat) : ProfileActionProduct p →* OddCriticalLocalGroup 2) g = _
  rw [Fin.addCases_left]
  rfl

private theorem contraction_pair_right (p : ↥(profileFiber R true)) (g : ProfileActionProduct p)
    (k : Fin p.val.2.toNat) :
    oddProfileContraction p g ⟨2,k.natAdd p.val.1.1.2⟩ = oddCriticalTripleToPair (g ⟨4,k⟩) := by
  change (Fin.addCases _ _ (k.natAdd p.val.1.1.2) : ProfileActionProduct p →* OddCriticalLocalGroup 2) g = _
  rw [Fin.addCases_right]
  rfl

private theorem contraction_full (p : ↥(profileFiber R true)) (J : Subgroup (ProfileActionProduct p))
    (hJ : HasFullProfileProductProjections p J) :
    HasFullProfileProductProjections (oddProfileToEven p) (J.map (oddProfileContraction p)) := by
  rintro ⟨i,j⟩ y
  suffices ∃ x : J, oddContractionCoord p ⟨i,j⟩ x.val = y by
    obtain ⟨x,hx⟩ := this
    exact ⟨⟨_,Subgroup.mem_map_of_mem _ x.property⟩,hx⟩
  fin_cases i
  · exact hJ ⟨0,j⟩ y
  · exact hJ ⟨1,j⟩ y
  · change Fin (p.val.1.1.2+p.val.2.toNat) at j
    refine Fin.addCases ?_ ?_ j
    · intro k
      obtain ⟨x,hx⟩ := hJ ⟨2,k⟩ y
      exact ⟨x,(contraction_pair_left p x.val k).trans hx⟩
    · intro k
      obtain ⟨v,hv⟩ := (oddCriticalPairSignEquiv.symm.surjective.comp (symmetricBlockSign_surjective 3)) y
      obtain ⟨x,hx⟩ := hJ ⟨4,k⟩ v
      exact ⟨x,(contraction_pair_right p x.val k).trans ((congrArg oddCriticalTripleToPair hx).trans hv)⟩
  · exact hJ ⟨3,j⟩ y
  · exact Fin.elim0 j
  · exact Fin.elim0 j

private theorem other_block_pow_four (i : Fin 6) (hi : i ≠ 4) (g : OddCriticalLocalGroup i) : g^4 = 1 := by
  have hsq : g^2 ∈ (profileBlock i).quotient.ker := by
    change (profileBlock i).quotient (g^2) = 1
    rw [map_pow,pow_two]
    apply Multiplicative.toAdd.injective
    exact ZModModule.add_self _
  by_cases hq : i = 0 ∨ i = 3
  · let B := profileQuadraticFactor i hq
    rw [show 4=2*2 by decide,pow_mul,B.square g,← pow_mul,Nat.mul_comm, pow_mul]
    have hf : B.flip.val^2 = 1 := congrArg Subtype.val B.flip_sq
    rw [hf,one_pow]
  · rw [show 4=2*2 by decide,pow_mul,even_profile_block_kernel_eq_one i hq hi _ hsq,one_pow]

private theorem ker_other_coord (p : ↥(profileFiber R true)) (g : (oddProfileContraction p).ker)
    (i : ProfileBlock true p.val) (hi : i.1 ≠ 4) : g.val i = 1 := by
  have he := MonoidHom.mem_ker.mp g.property
  obtain ⟨i,j⟩ := i
  fin_cases i
  · exact congrFun he ⟨0,j⟩
  · exact congrFun he ⟨1,j⟩
  · exact (contraction_pair_left p g.val j).symm.trans (congrFun he ⟨2,j.castAdd p.val.2.toNat⟩)
  · exact congrFun he ⟨3,j⟩
  · exact (hi rfl).elim
  · change g.val ⟨5,j⟩ = 1
    apply Subtype.ext
    exact Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _

private theorem triple_ker_fourth (x : OddCriticalLocalGroup 4) (hx : oddCriticalTripleToPair x = 1) : x^4 = x := by
  have h : x ∈ (symmetricBlockSign 3).ker := by
    change (profileBlock 4).quotient x = 1
    rw [← oddCriticalTripleToPair_sign,hx,map_one]
    rfl
  have hcube := pow_card_eq_one' (x := (⟨x,h⟩ : (symmetricBlockSign 3).ker))
  rw [threeBlockSign_card_ker] at hcube
  have hc : x^3 = 1 := congrArg Subtype.val hcube
  rw [show 4=3+1 by decide,pow_succ,hc,one_mul]

theorem oddProfileContraction_kernel_le (p : ↥(profileFiber R true)) (J : Subgroup (ProfileActionProduct p))
    (hJ : HasFullProfileProductProjections p J) : (oddProfileContraction p).ker ≤ J := by
  intro g hg
  by_cases ht : Nonempty (Fin p.val.2.toNat)
  · let k := ht.some
    let i : ProfileBlock true p.val := ⟨4,k⟩
    have hs : Subsingleton (Fin p.val.2.toNat) := by
      cases h : p.val.2 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> infer_instance
    obtain ⟨x,hx⟩ := hJ i (g i)
    have he : x.val^4 = g := by
      funext j
      by_cases hj : j.1 = 4
      · have hji : j = i := by
          obtain ⟨a,b⟩ := j
          change a = 4 at hj
          subst a
          exact congrArg (Sigma.mk (4 : Fin 6)) (hs.elim b k)
        subst j
        change (x.val i)^4 = g i
        change x.val i = g i at hx
        rw [hx]
        apply triple_ker_fourth
        exact (contraction_pair_right p g k).symm.trans (congrFun (MonoidHom.mem_ker.mp hg) _)
      · exact (other_block_pow_four j.1 hj _).trans (ker_other_coord p ⟨g,hg⟩ j hj).symm
    exact he ▸ J.pow_mem x.property 4
  · have he : g = 1 := by
      funext j
      apply ker_other_coord p ⟨g,hg⟩
      rintro h
      obtain ⟨a,b⟩ := j
      change a = 4 at h
      subst a
      exact ht ⟨b⟩
    exact he ▸ J.one_mem

private theorem contraction_kernel_comap (p : ↥(profileFiber R true)) :
    (profileProductQuotient (oddProfileToEven p)).ker.comap (oddProfileContraction p) =
      (profileProductQuotient p).ker := by
  ext g
  change profileProductQuotient _ (oddProfileContraction p g) = 1 ↔ profileProductQuotient p g = 1
  apply Iff.trans funext_iff
  apply Iff.trans _ funext_iff.symm
  change (∀ i, (profileBlock i.1).quotient (oddProfileContraction p g i) = 1) ↔
    ∀ i, (profileBlock i.1).quotient (g i) = 1
  constructor
  · rintro h ⟨i,j⟩
    fin_cases i
    · exact h ⟨0,j⟩
    · exact h ⟨1,j⟩
    · exact (congrArg (profileBlock 2).quotient (contraction_pair_left p g j)).symm.trans (h ⟨2,j.castAdd p.val.2.toNat⟩)
    · exact h ⟨3,j⟩
    · exact (oddCriticalTripleToPair_sign _).symm.trans ((congrArg (profileBlock 2).quotient (contraction_pair_right p g j)).symm.trans (h ⟨2,j.natAdd p.val.1.1.2⟩))
    · exact Subsingleton.elim (α := Multiplicative (Fin 0 → ZMod 2)) _ _
  · rintro h ⟨i,j⟩
    fin_cases i
    · exact h ⟨0,j⟩
    · exact h ⟨1,j⟩
    · change Fin (p.val.1.1.2+p.val.2.toNat) at j
      refine Fin.addCases ?_ ?_ j
      · intro k; exact (congrArg (profileBlock 2).quotient (contraction_pair_left p g k)).trans (h ⟨2,k⟩)
      · intro k; exact (congrArg (profileBlock 2).quotient (contraction_pair_right p g k)).trans ((oddCriticalTripleToPair_sign _).trans (h ⟨4,k⟩))
    · exact h ⟨3,j⟩
    · exact Fin.elim0 j
    · exact Fin.elim0 j

theorem card_odd_noncanonical_profile_product_le_even (p : ↥(profileFiber R true)) :
    Nat.card (NoncanonicalProfileProduct p) ≤ Nat.card (NoncanonicalProfileProduct (oddProfileToEven p)) :=
  card_odd_noncanonical_profile_product_le_of_quotient p (oddProfileContraction p)
    (contraction_full p) (oddProfileContraction_kernel_le p) (contraction_kernel_comap p)

end Erdos1162
