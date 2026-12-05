module

public import Erdos1162.ExtraspecialFiberAction
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Normalizer of the degree-eight extraspecial block

The normalizer of the extraspecial block in the permutations of its eight points is the centralizer
of its central flip, the group preserving its four pairs (`normalizer_block`). On the labels `Fin 8`
the normalizer of `finBlock` is the centralizer of `octetFlip` (`normalizer_finBlock`), and it has
order 384 (`card_normalizer_finBlock`).
-/

public section

namespace Erdos1162.ExtraspecialBlock

private lemma bit_add_self (b : Bit) : b + b = 0 := by
  have h : ∀ c : Bit, c + c = 0 := by decide
  exact h b

private lemma exists_fiberPerm (g : Equiv.Perm Point)
    (h : ∀ a : Plane, g (a, 1) = ((g (a, 0)).1, (g (a, 0)).2 + 1)) :
    ∃ π : Equiv.Perm Plane, ∃ t : Plane → Bit, ∀ p : Point, g p = (π p.1, p.2 + t p.1) := by
  let f (a : Plane) := (g (a, 0)).1
  let t (a : Plane) := (g (a, 0)).2
  have hg (a : Plane) (b : Bit) : g (a, b) = (f a, b + t a) := by
    have hbits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases hbits b with rfl | rfl
    · simp [f, t]
    · simpa [f, t, add_comm] using h a
  have hf : Function.Injective f := by
    intro a b hab
    have heq : g (a, t a) = g (b, t b) := by simp [hg, hab, bit_add_self]
    exact congrArg Prod.fst (g.injective heq)
  let π := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
  exact ⟨π, t, fun p => hg p.1 p.2⟩

private theorem normalizer_commutes_flip {g : Equiv.Perm Point} (hg : g ∈ Subgroup.normalizer block) :
    Commute g flip := by
  have hmem : MulAut.conj g flip ∈ block := (Subgroup.mem_normalizer_iff.mp hg flip).mp flip_mem
  have hcentral (h : Equiv.Perm Point) (hh : h ∈ block) : Commute (MulAut.conj g flip) h := by
    have hpre : (MulAut.conj g).symm h ∈ block := (Subgroup.mem_normalizer_iff''.mp hg h).mp hh
    simpa only [MulEquiv.apply_symm_apply] using (flip_commute_of_mem hpre).map (MulAut.conj g)
  rcases central_eq_one_or_flip hmem hcentral with h | h
  · exact (flip_ne_one ((MulAut.conj g).injective (h.trans (map_one _).symm))).elim
  · exact (mul_inv_eq_iff_eq_mul.mp h : g * flip = flip * g)

/-- The relabellings that preserve the extraspecial group are exactly the
permutations preserving the four pairs of its central involution. -/
theorem normalizer_block : Subgroup.normalizer block = Subgroup.centralizer {flip} := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    exact (normalizer_commutes_flip hg).eq
  · intro hc
    have hplane (a : Plane) :
        g (a, 1) = ((g (a, 0)).1, (g (a, 0)).2 + 1) := by
      simpa only [Equiv.Perm.mul_apply, flip_apply, zero_add] using
        DFunLike.congr_fun hc (a, 0)
    obtain ⟨π, t, h⟩ := exists_fiberPerm g hplane
    exact mem_normalizer_of_fiber_form π t g h

private theorem map_centralizer_singleton {G K : Type*} [Group G] [Group K] (e : G ≃* K) (g : G) :
    (Subgroup.centralizer ({g} : Set G)).map e.toMonoidHom =
      Subgroup.centralizer ({e g} : Set K) := by
  ext k
  obtain ⟨x, rfl⟩ := e.surjective k
  rw [Subgroup.mem_map_equiv, e.symm_apply_apply, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, e.injective.eq_iff]

/-- On eight labelled points, the extraspecial normalizer is the group
preserving the four pairs of the specified simultaneous flip. -/
theorem normalizer_finBlock : Subgroup.normalizer finBlock = Subgroup.centralizer {octetFlip} := by
  rw [finBlock, ← Subgroup.map_equiv_normalizer_eq, normalizer_block, map_centralizer_singleton,
    label_flip]

theorem card_normalizer_finBlock :
    Nat.card (Subgroup.normalizer (finBlock : Set (Equiv.Perm (Fin 8)))) = 384 := by
  rw [normalizer_finBlock, Equiv.Perm.nat_card_centralizer, octetFlip_cycleType]
  decide

end Erdos1162.ExtraspecialBlock
