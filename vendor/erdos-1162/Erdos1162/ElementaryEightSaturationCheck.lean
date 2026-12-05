module

public import Erdos1162.ElementaryEightAugmentation

/-!
# Saturation certificates for the regular eight-label menu

A checked `SaturationWitness` detects a translation difference outside `augmentation B` by a
functional that vanishes on that augmentation. For certified rows representing `B ≤ E`, suppose the
head certificate for the row of `B` passes and `|B| = 8 |augmentation B|`. If four distinct
translations have all their differences on `E` in `augmentation B`, then `B = E`, since the
certificate obstructs all but at most two translations for each strictly larger row
(`saturation_of_checked_heads`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

structure SaturationWitness where
  actor : BitVec 3
  vector : Word
  functional : Word

def SaturationWitness.check (w : SaturationWitness) (annihilators : List Word) (e : SeedRow) : Bool :=
  maskHas e.mask w.vector && annihilators.contains w.functional &&
    decide (dot w.functional (decode (displacement w.actor w.vector)) = 1)

theorem SaturationWitness.sound (w : SaturationWitness) (b e : SeedRow) (annihilators : List Word)
    (hc : w.check annihilators e = true) (hb : b.check = true)
    (ha : annihilators.all (annihilatorCheck b) = true) {B E : Submodule K V}
    (hB : ∀ a, maskHas b.mask a ↔ decode a ∈ B) (hE : ∀ a, maskHas e.mask a ↔ decode a ∈ E) :
    ∃ v ∈ E, (fun i => v (w.actor ^^^ i) + v i) ∉ augmentation B := by
  simp only [SaturationWitness.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  refine ⟨decode w.vector,(hE _).mp hc.1,?_⟩
  intro hv
  rw [← decode_displacement] at hv
  have hm : w.functional ∈ annihilators := by simpa using hc.2.1
  have hz := annihilatorCheck_sound b w.functional hb (List.all_eq_true.mp ha _ hm) hB hv
  rw [LinearMap.mem_ker,hc.2.2] at hz
  exact one_ne_zero hz

structure SaturationPair (n : ℕ) where
  upper : Fin n
  allowed : List (BitVec 3)
  obstructions : List SaturationWitness

def SaturationPair.check {n : ℕ} (p : SaturationPair n) (rows : Fin n → SeedRow)
    (annihilators : List Word) : Bool :=
  decide (p.allowed.length ≤ 2) && p.obstructions.all (fun w => w.check annihilators (rows p.upper)) &&
    (List.finRange 8).all fun g => p.allowed.contains (BitVec.ofNat 3 g.val) ||
      p.obstructions.any (fun w => w.actor == BitVec.ofNat 3 g.val)

theorem SaturationPair.sound {n : ℕ} (p : SaturationPair n) (rows : Fin n → SeedRow) (i : Fin n)
    (annihilators : List Word) (hc : p.check rows annihilators = true) (hb : (rows i).check = true)
    (ha : annihilators.all (annihilatorCheck (rows i)) = true) {B E : Submodule K V}
    (hB : ∀ a, maskHas (rows i).mask a ↔ decode a ∈ B)
    (hE : ∀ a, maskHas (rows p.upper).mask a ↔ decode a ∈ E)
    (D : Set (BitVec 3)) (hD : 4 ≤ Nat.card D)
    (haug : ∀ g ∈ D, ∀ v ∈ E, (fun j => v (g ^^^ j) + v j) ∈ augmentation B) : False := by
  simp only [SaturationPair.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  have hAllowed (g : BitVec 3) (hg : g ∈ D) : g ∈ p.allowed := by
    have h := List.all_eq_true.mp hc.2.2 ⟨g.toNat,g.isLt⟩ (List.mem_finRange _)
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,Bool.or_eq_true] at h
    rcases h with h | h
    · simpa using h
    · obtain ⟨w,hw,hg'⟩ := List.any_eq_true.mp h
      have he : w.actor = g := beq_iff_eq.mp hg'
      obtain ⟨v,hv,hbad⟩ := w.sound _ _ annihilators (List.all_eq_true.mp hc.2.1 w hw) hb ha hB hE
      exact (hbad (he.symm ▸ haug g hg v hv)).elim
  let f : D → ↥p.allowed.toFinset := fun g => ⟨g.val,List.mem_toFinset.mpr (hAllowed g.val g.property)⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  have hcard := Nat.card_le_card_of_injective f hf
  have hfin : Nat.card ↥p.allowed.toFinset = p.allowed.toFinset.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hfin] at hcard
  have hlen := List.toFinset_card_le p.allowed
  omega

inductive HeadCertificate (n : ℕ) where
  | low (generators : List (BitVec 3 × Word))
  | high (annihilators : List Word) (pairs : List (SaturationPair n))

def HeadCertificate.check {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) : HeadCertificate n → Bool
  | .low gs => lowHeadCheck (rows i) gs
  | .high annihilators ps => annihilators.all (annihilatorCheck (rows i)) &&
    ps.all (fun p => p.check rows annihilators) &&
    (List.finRange n).all fun j => (i == j) || !maskLe (rows i).mask (rows j).mask ||
      ps.any fun p => p.upper == j

private theorem maskLe_complete {m n : Mask} (h : ∀ w, maskHas m w → maskHas n w) : maskLe m n = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w := BitVec.ofNat 8 i
  have hw : w.toNat = i := by simp [w, Nat.mod_eq_of_lt hi]
  rw [← hw, BitVec.getLsbD_and]
  change (maskHas m w && maskHas n w) = maskHas m w
  by_cases hm : maskHas m w
  · simp [hm,h _ hm]
  · simp [hm]

/-- The head-three saturation implication follows from the checked finite menu. -/
theorem saturation_of_checked_heads {n : ℕ} (rows : Fin n → CertifiedRow)
    (i j : Fin n) (cert : HeadCertificate n)
    (hc : cert.check (fun k => (rows k).val) i = true)
    {B E : Submodule K V} (hBE : B ≤ E) (hhead : Nat.card B = 8*Nat.card (augmentation B))
    (hB : ∀ v, maskHas (rows i).val.mask v ↔ decode v ∈ B)
    (hE : ∀ v, maskHas (rows j).val.mask v ↔ decode v ∈ E)
    (D : Set (BitVec 3)) (hD : 4 ≤ Nat.card D)
    (haug : ∀ g ∈ D, ∀ v ∈ E, (fun k => v (g ^^^ k) + v k) ∈ augmentation B) : B = E := by
  by_cases h : i = j
  · subst j
    apply le_antisymm hBE
    intro v hv
    have hm := (hE (encode v)).mpr (by simpa only [decode_encode] using hv)
    simpa only [decode_encode] using (hB _).mp hm
  · cases cert with
    | low gs =>
      exact False.elim ((Nat.ne_of_lt (lowHeadCheck_sound _ _ hc hB)) hhead)
    | high annihilators ps =>
      have hle : maskLe (rows i).val.mask (rows j).val.mask = true :=
        maskLe_complete (fun v hv => (hE v).mpr (hBE ((hB v).mp hv)))
      simp only [HeadCertificate.check,Bool.and_eq_true,and_assoc] at hc
      have hcovered := List.all_eq_true.mp hc.2.2 j (List.mem_finRange _)
      have hAny : (ps.any fun p => p.upper == j) = true := by simpa [h,hle] using hcovered
      obtain ⟨p,hp,hj⟩ := List.any_eq_true.mp hAny
      have he : p.upper = j := beq_iff_eq.mp hj
      have hp' := List.all_eq_true.mp hc.2.1 p hp
      exact (p.sound _ i annihilators hp' (rows i).property hc.1 hB (he.symm ▸ hE) D hD haug).elim

end Erdos1162.ElementaryEightModule
