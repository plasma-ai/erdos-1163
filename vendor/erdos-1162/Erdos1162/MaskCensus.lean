module

public import Erdos1162.IndexTwoCensus
public import Erdos1162.TreeSylowOperations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Subgroup masks of the degree-eight binary-tree group

Defines 128-bit masks `Mask` of elements of the binary-tree group `Element`, with membership
`maskHas`, member sets `maskRow`, left translates `translated`, and the local check `closesAt`,
which tests that each eligible index-two adjunction of a row lies in a list of children.
`mask_complete_of_local` and `mask_complete` show that a list containing the trivial mask and closed
under these checks contains the member set of every subgroup of `Element`.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

abbrev Mask := BitVec 128

def maskHas (m : Mask) (g : Element) : Bool := m.getLsbD g.val.val

def maskRow (m : Mask) : Finset Element := Finset.univ.filter (fun g => maskHas m g)

@[simp] theorem mem_maskRow {m : Mask} {g : Element} : g ∈ maskRow m ↔ maskHas m g := by
  simp [maskRow]

def singletonMask (x : Element) : Mask := BitVec.twoPow 128 x.val.val

@[simp] theorem maskHas_singleton (x y : Element) : maskHas (singletonMask x) y ↔ x = y := by
  have h := x.val.isLt
  simp only [maskHas,singletonMask,BitVec.getLsbD_twoPow,Bool.and_eq_true,decide_eq_true_eq,h,true_and]
  exact ⟨fun he => elementLabel.injective (Fin.ext he),fun he => congrArg (fun g : Element => g.val.val) he⟩

def translatedList (g : Element) (m : Mask) : List Element → Mask
  | [] => 0
  | x :: xs => (if maskHas m x then singletonMask (g*x) else 0) ||| translatedList g m xs

theorem maskHas_translatedList (g : Element) (m : Mask) (xs : List Element) (y : Element) :
    maskHas (translatedList g m xs) y ↔ ∃ x ∈ xs, maskHas m x ∧ g*x = y := by
  induction xs with
  | nil => simp [translatedList,maskHas]
  | cons a xs ih =>
    have hb (u v : Mask) : maskHas (u ||| v) y ↔ maskHas u y ∨ maskHas v y := by
      simp [maskHas,Bool.or_eq_true]
    rw [translatedList,hb,ih]
    by_cases ha : maskHas m a
    · simp only [ha,ite_true,maskHas_singleton,List.mem_cons,exists_eq_or_imp,true_and]
    · simp only [ha,ite_false,show maskHas 0 y = false by simp [maskHas],Bool.false_eq_true,
        false_or,List.mem_cons,exists_eq_or_imp,false_and]

def translated (g : Element) (m : Mask) : Mask :=
  translatedList g m ((List.finRange 128).map Element.mk)

theorem maskHas_translated (g : Element) (m : Mask) (y : Element) :
    maskHas (translated g m) y ↔ maskHas m (g⁻¹*y) := by
  rw [translated,maskHas_translatedList]
  constructor
  · rintro ⟨x,_,hx,he⟩
    simpa only [← he,inv_mul_cancel_left] using hx
  · intro h
    exact ⟨g⁻¹*y,List.mem_map.mpr ⟨(g⁻¹*y).val,List.mem_finRange _,rfl⟩,h,by simp⟩

/-- At every eligible switch word, compute the corresponding left coset and test
membership of the extended mask in the given row's permitted children. -/
def closesAt (children : List Mask) (m : Mask) : Prop :=
  ∀ g : Element, maskHas m g = false → maskHas m (g*g) = true →
    (∀ x : Element, maskHas m x = true → maskHas m (g*x*g⁻¹) = true) →
    m ||| translated g m ∈ children

instance (children : List Mask) (m : Mask) : Decidable (closesAt children m) := by
  unfold closesAt
  infer_instance

/-- Every subgroup is represented once the local adjunction checks cover the rows. -/
theorem mask_complete_of_local (masks : List Mask) (base : (1 : Mask) ∈ masks)
    (checks : ∀ m ∈ masks, (∃ H : Subgroup Element, maskRow m = IndexTwoCensus.members H) →
      closesAt masks m) (N : Subgroup Element) :
    ∃ m ∈ masks, IndexTwoCensus.members N = maskRow m := by
  classical
  let rows := masks.toFinset.image maskRow
  have hbase : maskRow 1 = {1} := by decide +kernel
  have hbase' : ({1} : Finset Element) ∈ rows :=
    hbase ▸ Finset.mem_image.mpr ⟨1,List.mem_toFinset.mpr base,rfl⟩
  have hlocal (H : Subgroup Element) (hrow : IndexTwoCensus.members H ∈ rows) (g : Element)
      (hg0 : g ∉ IndexTwoCensus.members H) (hg2 : g*g ∈ IndexTwoCensus.members H)
      (hconj : ∀ n ∈ IndexTwoCensus.members H, g*n*g⁻¹ ∈ IndexTwoCensus.members H) :
      IndexTwoCensus.members H ∪ (IndexTwoCensus.members H).image (fun n => g*n) ∈ rows := by
    obtain ⟨m,hm,heqm⟩ := Finset.mem_image.mp hrow
    rw [← heqm] at hg0 hg2 hconj ⊢
    have hg0' : maskHas m g = false := Bool.eq_false_iff.mpr fun h => hg0 (mem_maskRow.mpr h)
    have hchild := checks m (List.mem_toFinset.mp hm) ⟨H,heqm⟩ g hg0' (mem_maskRow.mp hg2)
      (fun x hx => mem_maskRow.mp (hconj x (mem_maskRow.mpr hx)))
    have heq : maskRow (m ||| translated g m) = maskRow m ∪ (maskRow m).image (fun n => g*n) := by
      ext x
      have hb : maskHas (m ||| translated g m) x ↔ maskHas m x ∨ maskHas (translated g m) x := by
        simp [maskHas,Bool.or_eq_true]
      simp only [mem_maskRow,hb,maskHas_translated,Finset.mem_union,Finset.mem_image]
      apply or_congr_right
      exact ⟨fun h => ⟨g⁻¹*x,h,by simp⟩,
        fun ⟨y,hy,hh⟩ => by simpa only [← hh,inv_mul_cancel_left] using hy⟩
    rw [← heq]
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hchild,rfl⟩
  obtain ⟨m,hm,he⟩ := Finset.mem_image.mp (IndexTwoCensus.complete_of_local element_isPGroup rows hbase' hlocal N)
  exact ⟨m,List.mem_toFinset.mp hm,he.symm⟩

theorem mask_complete (masks : List Mask) (base : (1 : Mask) ∈ masks)
    (checks : ∀ m ∈ masks, closesAt masks m) (N : Subgroup Element) :
    ∃ m ∈ masks, IndexTwoCensus.members N = maskRow m :=
  mask_complete_of_local masks base (fun m hm _ => checks m hm) N

/-- info: 'Erdos1162.TreeSylowEight.mask_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mask_complete

end Erdos1162.TreeSylowEight
