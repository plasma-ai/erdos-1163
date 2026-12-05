module

public import Erdos1162.QuartetCubicWreathCore
import Erdos1162.ImprimitiveEmbedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Kernel classes of the cubic kernel

For homomorphisms `ρ : A → W(B, Q, I)` and `f : B → S₃`, the cubic kernel `K_f` is the kernel of
`F_{sgn ∘ f} ∘ ρ` (`Erdos1162.quartetCubicCore`), normal in `A`, with one coordinate homomorphism
`κ_i : K_f → B`, `κ_i(x) = b_i(x)`, per block `i` (`Erdos1162.quartetCubicCoordinate`). Two blocks
lie in the same kernel class when their coordinates have the same kernel.

Conjugation by `x ∈ A` carries `ker κ_i` onto `ker κ_{η(x) i}`, so the kernel classes are blocks of
the action of `A` on `I` through the block projection `η`. When `A` is transitive on four blocks
and the kernels are not all equal, the degree product leaves at most two blocks in each kernel
class, and two labels tell apart the blocks of each kernel class.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {A B Q I : Type} [Group A] [Group B] [Group Q] [MulAction Q I]

/-- The kernel class of the block `i`: the blocks `j` with `ker κ_j = ker κ_i`, for the
coordinates `κ` of the cubic kernel of `ρ : A → W(B, Q, I)` and `f : B → S₃`. -/
def cubicKernelClass (ρ : A →* WreathProduct B Q I) (f : B →* Equiv.Perm (Fin 3)) (i : I) :
    Set I :=
  {j | (quartetCubicCoordinate ρ f j).ker = (quartetCubicCoordinate ρ f i).ker}

/-- `j` lies in the kernel class of `i` exactly when `ker κ_j = ker κ_i`. -/
@[simp]
theorem mem_cubicKernelClass {ρ : A →* WreathProduct B Q I} {f : B →* Equiv.Perm (Fin 3)}
    {i j : I} :
    j ∈ cubicKernelClass ρ f i ↔
      (quartetCubicCoordinate ρ f j).ker = (quartetCubicCoordinate ρ f i).ker :=
  Iff.rfl

variable {ρ : A →* WreathProduct B Q I} {f : B →* Equiv.Perm (Fin 3)}

/-- Conjugation by `x` carries `ker κ_i` onto `ker κ_{η(x) i}`: `κ_{η(x) i}(x y x⁻¹) = 1`
exactly when `κ_i(y) = 1`. -/
private theorem conjNormal_mem_ker_quartetCubicCoordinate_smul_iff (x : A)
    (y : quartetCubicCore ρ f) (i : I) :
    MulAut.conjNormal x y ∈ (quartetCubicCoordinate ρ f ((ρ x).right • i)).ker ↔
      y ∈ (quartetCubicCoordinate ρ f i).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, quartetCubicCoordinate_conj, conj_eq_one_iff]

/-- Conjugation by `x` preserves kernel classes: `ker κ_i = ker κ_j` implies
`ker κ_{η(x) i} = ker κ_{η(x) j}`. -/
private theorem ker_quartetCubicCoordinate_smul_eq (x : A) {i j : I}
    (h : (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker) :
    (quartetCubicCoordinate ρ f ((ρ x).right • i)).ker =
      (quartetCubicCoordinate ρ f ((ρ x).right • j)).ker := by
  ext z
  obtain ⟨y, rfl⟩ := (MulAut.conjNormal x).surjective z
  rw [conjNormal_mem_ker_quartetCubicCoordinate_smul_iff,
    conjNormal_mem_ker_quartetCubicCoordinate_smul_iff, h]

/-- `ker κ_{η(x) i} = ker κ_{η(x) j}` exactly when `ker κ_i = ker κ_j`. -/
private theorem ker_quartetCubicCoordinate_smul_eq_iff (x : A) {i j : I} :
    (quartetCubicCoordinate ρ f ((ρ x).right • i)).ker =
        (quartetCubicCoordinate ρ f ((ρ x).right • j)).ker ↔
      (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker := by
  refine ⟨fun h => ?_, ker_quartetCubicCoordinate_smul_eq x⟩
  have h' := ker_quartetCubicCoordinate_smul_eq x⁻¹ h
  simpa only [map_inv, SemidirectProduct.inv_right, inv_smul_smul] using h'

/-- Every kernel class has at most two blocks: let `I` have four elements, let `A` be transitive
on `I` through the block projection, and let the kernels `ker κ_i` not all be equal. -/
theorem natCard_cubicKernelClass_le_two [Finite I] (hI : Nat.card I = 4)
    (htrans : ∀ i j : I, ∃ x : A, (ρ x).right • i = j)
    (hne : ∃ i j : I, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker)
    (k : I) : Nat.card (cubicKernelClass ρ f k) ≤ 2 := by
  -- `A` acts on the blocks through the block projection
  let : MulAction A I := MulAction.compHom I (blockProjection.comp ρ)
  have : IsPretransitive A I := ⟨htrans⟩
  -- the translates of a kernel class are kernel classes
  have hsmul (x : A) : x • cubicKernelClass ρ f k = cubicKernelClass ρ f ((ρ x).right • k) := by
    ext j
    have hj : (ρ x).right • (x⁻¹ • j) = j := by
      show (ρ x).right • (ρ x⁻¹).right • j = j
      rw [map_inv, SemidirectProduct.inv_right, smul_inv_smul]
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem_cubicKernelClass, mem_cubicKernelClass,
      ← ker_quartetCubicCoordinate_smul_eq_iff x, hj]
  have hblock : IsBlock A (cubicKernelClass ρ f k) := by
    rw [isBlock_iff_smul_eq_of_nonempty]
    rintro x ⟨j, hjx, hjk⟩
    rw [hsmul x] at hjx ⊢
    ext l
    rw [mem_cubicKernelClass, mem_cubicKernelClass, ← mem_cubicKernelClass.mp hjx,
      mem_cubicKernelClass.mp hjk]
  have hprod := card_mul_card_blockSystem hblock ⟨k, mem_cubicKernelClass.mpr rfl⟩
  -- a block outside the class of `k`, and a translate of the class containing it
  obtain ⟨j, hj⟩ : ∃ j, j ∉ cubicKernelClass ρ f k := by
    obtain ⟨i₁, i₂, h⟩ := hne
    by_cases h₁ : i₁ ∈ cubicKernelClass ρ f k
    · exact ⟨i₂, fun h₂ =>
        h ((mem_cubicKernelClass.mp h₁).trans (mem_cubicKernelClass.mp h₂).symm)⟩
    · exact ⟨i₁, h₁⟩
  obtain ⟨x, hx⟩ := htrans k j
  have htwo : 2 ≤ Nat.card (blockSystem A (cubicKernelClass ρ f k)) := by
    have hne' : (⟨_, mem_orbit_self _⟩ : blockSystem A (cubicKernelClass ρ f k)) ≠
        ⟨x • cubicKernelClass ρ f k, mem_orbit _ x⟩ := by
      intro h
      have hC : cubicKernelClass ρ f k = x • cubicKernelClass ρ f k := congrArg Subtype.val h
      have hjx : j ∈ x • cubicKernelClass ρ f k := by
        rw [hsmul x, hx]
        exact mem_cubicKernelClass.mpr rfl
      exact hj (by rw [hC]; exact hjx)
    exact Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hne'⟩⟩
  rw [hI] at hprod
  have := Nat.mul_le_mul_left (Nat.card (cubicKernelClass ρ f k)) htwo
  omega

/-- Two labels distinguish the blocks of a kernel class: let `I` have four elements, let `A` be
transitive on `I` through the block projection, and let the kernels `ker κ_i` not all be equal.
Then some labelling `χ : I → {0, 1}` gives different labels to different blocks of the same kernel
class: `ker κ_i = ker κ_j` and `χ(i) = χ(j)` imply `i = j`. -/
theorem exists_label_injOn_cubicKernelClass [Finite I] (hI : Nat.card I = 4)
    (htrans : ∀ i j : I, ∃ x : A, (ρ x).right • i = j)
    (hne : ∃ i j : I, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker) :
    ∃ χ : I → Fin 2, ∀ i j,
      (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker →
        χ i = χ j → i = j := by
  classical
  -- an embedding into `{0, 1}` of the blocks whose coordinate has kernel `H`
  have hemb (H : Subgroup (quartetCubicCore ρ f)) :
      Nonempty ({j : I // (quartetCubicCoordinate ρ f j).ker = H} ↪ Fin 2) := by
    by_cases hH : ∃ i, (quartetCubicCoordinate ρ f i).ker = H
    · obtain ⟨i, rfl⟩ := hH
      let : Fintype (cubicKernelClass ρ f i) := Fintype.ofFinite _
      exact Function.Embedding.nonempty_of_card_le (α := cubicKernelClass ρ f i) (by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
        exact natCard_cubicKernelClass_le_two hI htrans hne i)
    · exact ⟨⟨fun j => absurd ⟨j.1, j.2⟩ hH, fun j => absurd ⟨j.1, j.2⟩ hH⟩⟩
  let emb (H : Subgroup (quartetCubicCore ρ f)) := Classical.choice (hemb H)
  refine ⟨fun j => emb _ ⟨j, rfl⟩, fun i j hij hχ => ?_⟩
  have hcast (H : Subgroup (quartetCubicCore ρ f))
      (hj : (quartetCubicCoordinate ρ f j).ker = H) : emb H ⟨j, hj⟩ = emb _ ⟨j, rfl⟩ := by
    subst hj
    rfl
  dsimp only at hχ
  rw [← hcast _ hij.symm] at hχ
  exact congrArg Subtype.val ((emb _).injective hχ)

end Erdos1162
