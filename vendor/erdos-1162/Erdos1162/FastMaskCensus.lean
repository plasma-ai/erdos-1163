module

public import Erdos1162.MaskCensus

/-!
# Certified rows for the fast subgroup mask census

A `FastRow` stores a mask, a member list and candidate extensions paired with coset representatives.
`FastRow.checked` verifies membership, checks each extension mask against the union of the row and
its translate, and requires each uncovered element `g` outside the row to have `g*g` outside the row
or `g*x*g` outside it for some member `x`. If the mask represents a subgroup and the extension masks
lie in the target list, `FastRow.closesAt` gives local closure for a checked row.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

/-- Store each distinct child once with its coset representative. A rejected
candidate has either a square outside the row or a conjugation counterexample. -/
structure FastRow where
  mask : Mask
  members : List Element
  extensions : List (Element × Mask)

def FastRow.covered (r : FastRow) : Mask :=
  r.extensions.foldr (fun entry mask => entry.2 ||| mask) 0

def FastRow.blocked (r : FastRow) (g : Element) : Prop :=
  ∃ x ∈ r.members, maskHas r.mask (g*x*g) = false

instance (r : FastRow) (g : Element) : Decidable (r.blocked g) := by
  unfold FastRow.blocked
  infer_instance

def FastRow.checked (r : FastRow) : Prop :=
  (∀ x : Element, maskHas r.mask x ↔ x ∈ r.members) ∧
    (∀ entry ∈ r.extensions, entry.2 = r.mask ||| translatedList entry.1 r.mask r.members) ∧
    ∀ g : Element, maskHas r.mask g = true ∨ maskHas r.covered g = true ∨
      maskHas r.mask (g*g) = false ∨ r.blocked g

instance (r : FastRow) : Decidable r.checked := by
  unfold FastRow.checked
  infer_instance

private theorem maskHas_covered (extensions : List (Element × Mask)) (g : Element) :
    maskHas (extensions.foldr (fun entry mask => entry.2 ||| mask) 0) g ↔
      ∃ entry ∈ extensions, maskHas entry.2 g := by
  induction extensions with
  | nil => simp [maskHas]
  | cons e es ih =>
    change maskHas (e.2 ||| es.foldr (fun entry mask => entry.2 ||| mask) 0) g ↔ _
    have hb : maskHas (e.2 ||| es.foldr (fun entry mask => entry.2 ||| mask) 0) g ↔
        maskHas e.2 g ∨ maskHas (es.foldr (fun entry mask => entry.2 ||| mask) 0) g := by
      simp [maskHas,Bool.or_eq_true]
    simp only [hb,ih,List.mem_cons,exists_eq_or_imp]

private theorem maskHas_or (u v : Mask) (x : Element) :
    maskHas (u ||| v) x ↔ maskHas u x ∨ maskHas v x := by
  simp [maskHas,Bool.or_eq_true]

/-- One coset computation per distinct child suffices for all its representatives. -/
theorem FastRow.closesAt (r : FastRow) (h : r.checked)
    {N : Subgroup Element} (hm : maskRow r.mask = IndexTwoCensus.members N)
    (rows : List Mask) (hchildren : ∀ entry ∈ r.extensions, entry.2 ∈ rows) :
    closesAt rows r.mask := by
  intro g hg0 hg2 hnormal
  have hmem (x : Element) : maskHas r.mask x ↔ x ∈ N := by
    rw [← mem_maskRow,hm,IndexTwoCensus.mem_members]
  have hcovered : maskHas r.covered g := by
    rcases h.2.2 g with he | he | he | he
    · simp [hg0] at he
    · exact he
    · simp [hg2] at he
    · obtain ⟨x,hx,hx0⟩ := he
      have hc := (hmem _).mp (hnormal x ((h.1 x).mpr hx))
      have hp := N.mul_mem hc ((hmem _).mp hg2)
      rw [mul_assoc (g*x),← mul_assoc g⁻¹,inv_mul_cancel,one_mul] at hp
      have hf := (hmem _).mpr hp
      simp [hf] at hx0
  obtain ⟨⟨rep,child⟩,hentry,hgchild⟩ := (maskHas_covered r.extensions g).mp hcovered
  have htranslated (x : Element) :
      maskHas (translatedList rep r.mask r.members) x ↔ maskHas (translated rep r.mask) x := by
    rw [maskHas_translatedList,translated,maskHas_translatedList]
    simp only [← h.1,List.mem_map]
    exact ⟨fun ⟨y,_,hy,he⟩ => ⟨y,⟨y.val,List.mem_finRange _,rfl⟩,hy,he⟩,
      fun ⟨y,_,hy,he⟩ => ⟨y,hy,hy,he⟩⟩
  have hext : child = r.mask ||| translated rep r.mask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let x : Element := ⟨⟨i,hi⟩⟩
    change maskHas child x = maskHas (r.mask ||| translated rep r.mask) x
    apply Bool.eq_iff_iff.mpr
    have he : child = r.mask ||| translatedList rep r.mask r.members := h.2.1 (rep,child) hentry
    rw [he,maskHas_or,maskHas_or,htranslated]
  have hrep : rep⁻¹*g ∈ N := by
    rw [← hmem]
    rw [hext,maskHas_or,maskHas_translated] at hgchild
    exact hgchild.resolve_left (by simp [hg0])
  have heq : r.mask ||| translated g r.mask = child := by
    rw [hext]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let x : Element := ⟨⟨i,hi⟩⟩
    change maskHas (r.mask ||| translated g r.mask) x = maskHas (r.mask ||| translated rep r.mask) x
    apply Bool.eq_iff_iff.mpr
    simp only [maskHas_or,maskHas_translated,hmem]
    apply or_congr_right
    have hf : g = rep*(rep⁻¹*g) := (mul_inv_cancel_left rep g).symm
    conv_lhs => rw [hf,mul_inv_rev,mul_assoc]
    exact N.mul_mem_cancel_left (N.inv_mem hrep)
  rw [heq]
  exact hchildren (rep,child) hentry

/-- info: 'Erdos1162.TreeSylowEight.FastRow.closesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FastRow.closesAt

end Erdos1162.TreeSylowEight
