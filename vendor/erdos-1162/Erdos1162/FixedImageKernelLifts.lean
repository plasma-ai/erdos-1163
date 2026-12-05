module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Coset.Card

/-!
# Subgroups with fixed image and kernel intersection

Let `f : G → Q` be a homomorphism of groups with `G` finite, let `U ≤ Q` have generators indexed by
a finite type `ι`, and let `N ≤ G`. If `N ∩ ker f` is normal in `ker f`, then
`card_fixed_image_kernel_le` bounds the number of subgroups `J` satisfying `f(J) = U` and
`J ∩ ker f = N` by `|ker f ⧸ (N ∩ ker f)|^{|ι|}`.
-/

@[expose] public section

namespace Erdos1162

/-- For a fixed image and kernel intersection, a subgroup is determined by the
kernel cosets of chosen lifts of image generators. -/
theorem card_fixed_image_kernel_le {G Q ι : Type*} [Group G] [Group Q] [Finite G]
    [Finite ι] (f : G →* Q) (U : Subgroup Q) (N : Subgroup G)
    [(N.comap f.ker.subtype).Normal] (b : ι → Q)
    (hb : Subgroup.closure (Set.range b) = U) :
    Nat.card {J : Subgroup G // J.map f = U ∧ J ⊓ f.ker = N} ≤
      Nat.card (f.ker ⧸ N.comap f.ker.subtype) ^ Nat.card ι := by
  classical
  let F := {J : Subgroup G // J.map f = U ∧ J ⊓ f.ker = N}
  by_cases hF : Nonempty F
  · let J₀ : F := Classical.choice hF
    have hex (J : F) (i : ι) : ∃ a ∈ J.1, f a = b i := by
      have hmem : b i ∈ U := hb ▸ Subgroup.subset_closure ⟨i, rfl⟩
      rw [← J.2.1] at hmem
      exact hmem
    let a (J : F) (i : ι) : G := Classical.choose (hex J i)
    have ha (J : F) (i : ι) : a J i ∈ J.1 ∧ f (a J i) = b i :=
      Classical.choose_spec (hex J i)
    let d (J : F) (i : ι) : f.ker := ⟨a J i / a J₀ i, by
      simp [MonoidHom.mem_ker, (ha J i).2, (ha J₀ i).2]⟩
    let encode (J : F) (i : ι) : f.ker ⧸ N.comap f.ker.subtype :=
      QuotientGroup.mk' (N.comap f.ker.subtype) (d J i)
    have hle {J H : F} (he : encode J = encode H) : J.1 ≤ H.1 := by
      have hN (K : F) : N ≤ K.1 := K.2.2.symm.le.trans inf_le_left
      have hgen (i : ι) : a J i ∈ H.1 := by
        have hcoset : d J i / d H i ∈ N.comap f.ker.subtype :=
          QuotientGroup.eq_iff_div_mem.mp (congrFun he i)
        change (a J i / a J₀ i) / (a H i / a J₀ i) ∈ N at hcoset
        have hdiv : a J i / a H i ∈ N := by
          rwa [div_div_div_cancel_right] at hcoset
        have hmul := H.1.mul_mem (hN H hdiv) (ha H i).1
        simpa using hmul
      let L := Subgroup.closure (Set.range (a J))
      have hL (K : Subgroup G) (h : ∀ i, a J i ∈ K) : L ≤ K :=
        (Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr h)
      have hLJ := hL J.1 fun i => (ha J i).1
      have hLH := hL H.1 hgen
      have hmap : L.map f = U := by
        change (Subgroup.closure (Set.range (a J))).map f = U
        have hrange : f '' Set.range (a J) = Set.range b := by
          ext z
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, (ha J i).2.symm⟩
          · rintro ⟨i, rfl⟩
            exact ⟨a J i, ⟨i, rfl⟩, (ha J i).2⟩
        rw [MonoidHom.map_closure, hrange, hb]
      intro x hx
      have hfx : f x ∈ L.map f := hmap.symm ▸ J.2.1 ▸ Subgroup.mem_map_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := hfx
      have hdiff : x / y ∈ J.1 ⊓ f.ker := ⟨J.1.div_mem hx (hLJ hy), by
        simp [hyx]⟩
      rw [J.2.2] at hdiff
      simpa using H.1.mul_mem (hN H hdiff) (hLH hy)
    have hinj : Function.Injective encode := fun _ _ h =>
      Subtype.ext (le_antisymm (hle h) (hle h.symm))
    exact (Nat.card_le_card_of_injective encode hinj).trans_eq Nat.card_fun
  · let : IsEmpty F := not_nonempty_iff.mp hF
    change Nat.card F ≤ _
    simp

end Erdos1162

/-- info: 'Erdos1162.card_fixed_image_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.card_fixed_image_kernel_le
