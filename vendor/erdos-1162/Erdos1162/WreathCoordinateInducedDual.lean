module

public import Erdos1162.ElementaryCompressionDualCapacity
public import Erdos1162.WreathCoordinateRepresentation

/-!
# Dual coordinate representations through induction

For `ρ : G → D ≀_I Q` and a representation `ℓ` of `D`, `wreathCoordinateStabilizerRepresentation`
gives the action of a block stabilizer in `G` on its fibre. When the top map is onto and `Q` acts
transitively on `I`, the coordinate representation embeds in the representation coinduced from that
stabilizer. For finite `G`, if every subrepresentation of the representation induced from the local
dual has at most `t` generators, `wreath_coordinate_dual_uniform_of_induced` gives the same bound
for every subrepresentation of the dual coordinate representation.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction

namespace Erdos1162

open WreathProduct

section

variable {G D Q I k V : Type} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V]
  (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V) (i : I)

/-- The local coordinate representation on the original block stabilizer. -/
def wreathCoordinateStabilizerRepresentation :
    Representation k (compressionCoordinateStabilizer ρ i) V :=
  ℓ.comp (compressionStabilizerComponent ρ i)

private def wreathCoordinateToCoind :
    (wreathCoordinateRepresentation ρ ℓ).IntertwiningMap
      (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
        (wreathCoordinateStabilizerRepresentation ρ ℓ i)) := by
  let μ := wreathCoordinateRepresentation ρ ℓ
  refine
    { toFun := fun v => ⟨fun a => μ a v i, ?_⟩
      map_add' := ?_
      map_smul' := ?_
      isIntertwining' := ?_ }
  · intro b a
    change μ (b.val*a) v i = wreathCoordinateStabilizerRepresentation ρ ℓ i b (μ a v i)
    rw [map_mul,Module.End.mul_apply,wreathCoordinateRepresentation_apply]
    have hb : (ρ b.val).right⁻¹ • i = i :=
      inv_smul_eq_iff.mpr (compressionCoordinateStabilizer_fixed ρ i b).symm
    rw [hb]
    rfl
  · intro v w
    apply Subtype.ext
    funext a
    change (μ a (v+w)) i = (μ a v) i+(μ a w) i
    rw [map_add]
    rfl
  · intro s v
    apply Subtype.ext
    funext a
    change (μ a (s • v)) i = s • (μ a v) i
    rw [map_smul]
    rfl
  · intro a
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext b
    change (μ b (μ a v)) i = (μ (b*a) v) i
    rw [map_mul,Module.End.mul_apply]

private theorem wreathCoordinateToCoind_injective [IsPretransitive Q I]
    (hTop : Function.Surjective (wreathTopHom ρ)) :
    Function.Injective (wreathCoordinateToCoind ρ ℓ i) := by
  intro v w h
  funext j
  obtain ⟨q,hq⟩ := exists_smul_eq Q j i
  obtain ⟨a,ha⟩ := hTop q
  have haj : (ρ a).right⁻¹ • i = j := inv_smul_eq_iff.mpr (ha.symm ▸ hq).symm
  have hf := congrArg (fun f => f.val a) h
  change wreathCoordinateRepresentation ρ ℓ a v i = wreathCoordinateRepresentation ρ ℓ a w i at hf
  rw [wreathCoordinateRepresentation_apply,wreathCoordinateRepresentation_apply,haj] at hf
  let d := (ρ a).left i
  have cancel (x : V) : ℓ d⁻¹ (ℓ d x) = x := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  have he := congrArg (fun x => ℓ d⁻¹ x) hf
  change ℓ d⁻¹ (ℓ d (v j)) = ℓ d⁻¹ (ℓ d (w j)) at he
  rwa [cancel,cancel] at he

/-- The dual of the original coordinate representation inherits uniform
generation from induction of the dual at the original block stabilizer. -/
theorem wreath_coordinate_dual_uniform_of_induced [Finite G] [IsPretransitive Q I]
    (hTop : Function.Surjective (wreathTopHom ρ)) {t : ℕ}
    (hgen : SubrepresentationsGeneratedByAtMost
      (Representation.ind (compressionCoordinateStabilizer ρ i).subtype
        (wreathCoordinateStabilizerRepresentation ρ ℓ i).dual) t) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ ℓ).dual t := by
  let H := compressionCoordinateStabilizer ρ i
  let σ := wreathCoordinateStabilizerRepresentation ρ ℓ i
  let f := wreathCoordinateToCoind ρ ℓ i
  have hf : Function.Injective f.toLinearMap :=
    wreathCoordinateToCoind_injective ρ ℓ i hTop
  apply (hgen.of_surjective_intertwining (inducedDualToCoinducedDual H σ)
    (inducedDualToCoinducedDual_surjective H σ)).of_surjective_intertwining (intertwiningTranspose f)
  exact LinearMap.dualMap_surjective_of_injective hf

end

end Erdos1162

/-- info: 'Erdos1162.wreath_coordinate_dual_uniform_of_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.wreath_coordinate_dual_uniform_of_induced
