module

public import Erdos1162.WreathProduct
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Coordinatewise maps of wreath products

For a homomorphism `ρ : A →* W(B, Q, I)` and a homomorphism `f : B →* C`, the coordinatewise map
`F_f : W(B, Q, I) →* W(C, Q, I)` gives the composite `ψ = F_f ∘ ρ`. Its kernel `K` lies in the
copy of `(ker f)^I` in the base group, and is controlled by its coordinate homomorphisms
`c_i : K →* ker f`. Under the surjectivity condition on the block stabilizers, each image
`c_i(K)` is normal, and `A ⧸ K` embeds in `W(C, Q, I)` with image `ψ(A)`.
-/

@[expose] public section

namespace Erdos1162

namespace WreathProduct

variable {A B C Q I : Type*} [Group A] [Group B] [Group C] [Group Q] [MulAction Q I]

/-- The block stabilizer `A_i = {a | q(a) • i = i}` of `i` for a homomorphism
`ρ : A →* W(B, Q, I)` with `ρ a = (b(a), q(a))`. -/
def blockStabilizer (ρ : A →* WreathProduct B Q I) (i : I) : Subgroup A :=
  (MulAction.stabilizer Q i).comap (blockProjection.comp ρ)

/-- `a` lies in the block stabilizer of `i` exactly when `q(a)` fixes `i`. -/
@[simp]
theorem mem_blockStabilizer {ρ : A →* WreathProduct B Q I} {i : I} {a : A} :
    a ∈ blockStabilizer ρ i ↔ (ρ a).right • i = i :=
  Iff.rfl

/-- The coordinate homomorphism `A_i →* B`, `a ↦ b_i(a)`, on the block stabilizer of `i`. -/
def blockCoordinate (ρ : A →* WreathProduct B Q I) (i : I) : blockStabilizer ρ i →* B where
  toFun a := (ρ a).left i
  map_one' := by
    show (ρ 1).left i = 1
    simp
  map_mul' a b := by
    have ha : (ρ a).right⁻¹ • i = i := inv_smul_eq_iff.mpr (mem_blockStabilizer.mp a.2).symm
    show (ρ ((a : A) * (b : A))).left i = (ρ a).left i * (ρ b).left i
    rw [map_mul, mul_left_apply, ha]

/-- The coordinate homomorphism at `i` sends `a` to `b_i(a)`. -/
@[simp]
theorem blockCoordinate_apply (ρ : A →* WreathProduct B Q I) (i : I) (a : blockStabilizer ρ i) :
    blockCoordinate ρ i a = (ρ a).left i :=
  rfl

/-- The surjectivity condition on the block stabilizers: every coordinate homomorphism
`A_i →* B` is onto. -/
def SurjectiveOnBlockStabilizers (ρ : A →* WreathProduct B Q I) : Prop :=
  ∀ i, Function.Surjective (blockCoordinate ρ i)

/-- The coordinatewise map `(b, q) ↦ (f ∘ b, q)` from `W(B, Q, I)` to `W(C, Q, I)`. -/
def map (f : B →* C) : WreathProduct B Q I →* WreathProduct C Q I :=
  SemidirectProduct.map (f.compLeft I) (MonoidHom.id Q) fun _ => MonoidHom.ext fun _ => rfl

/-- The base coordinate of `F_f(b, q)` at `j` is `f(b_j)`. -/
@[simp]
theorem map_left_apply (f : B →* C) (w : WreathProduct B Q I) (j : I) :
    (map f w).left j = f (w.left j) :=
  rfl

/-- The block projection of `F_f(b, q)` is `q`. -/
@[simp]
theorem map_right (f : B →* C) (w : WreathProduct B Q I) : (map f w).right = w.right :=
  rfl

/-- The coordinatewise map of an injective homomorphism is injective. -/
theorem map_injective {f : B →* C} (hf : Function.Injective f) :
    Function.Injective (map f : WreathProduct B Q I →* WreathProduct C Q I) := by
  intro w v h
  have hleft := congrArg SemidirectProduct.left h
  have hright := congrArg SemidirectProduct.right h
  exact ext (fun j => hf (congrFun hleft j)) hright

/-- The block stabilizers of `ρ` and of `F_f ∘ ρ` agree. -/
theorem blockStabilizer_map_comp (f : B →* C) (ρ : A →* WreathProduct B Q I) (i : I) :
    blockStabilizer ((map f).comp ρ) i = blockStabilizer ρ i :=
  Subgroup.ext fun _ => by simp only [mem_blockStabilizer, MonoidHom.comp_apply, map_right]

/-- The image of the block stabilizer of `i` under the coordinate homomorphism for `F_f ∘ ρ` is
the image under `f` of its image under the coordinate homomorphism for `ρ`. -/
theorem range_blockCoordinate_map_comp (f : B →* C) (ρ : A →* WreathProduct B Q I) (i : I) :
    (blockCoordinate ((map f).comp ρ) i).range = (blockCoordinate ρ i).range.map f := by
  ext c
  rw [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : (a : A) ∈ blockStabilizer ρ i := by simpa using mem_blockStabilizer.mp a.2
    exact ⟨blockCoordinate ρ i ⟨a, ha⟩, MonoidHom.mem_range.mpr ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hb
    have ha : (a : A) ∈ blockStabilizer ((map f).comp ρ) i := by
      simpa using mem_blockStabilizer.mp a.2
    exact ⟨⟨a, ha⟩, rfl⟩

/-- An element lies in the kernel of the coordinatewise map exactly when its block projection is
trivial and all its base coordinates lie in `ker f`. -/
theorem mem_ker_map {f : B →* C} {w : WreathProduct B Q I} :
    w ∈ (map f).ker ↔ w.right = 1 ∧ ∀ i, w.left i ∈ f.ker := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff, funext_iff, and_comm]
  exact Iff.rfl

/-- The kernel of the coordinatewise map is the copy of `(ker f)^I` in the base group. -/
theorem ker_map (f : B →* C) :
    (map f : WreathProduct B Q I →* WreathProduct C Q I).ker =
      (Subgroup.pi Set.univ fun _ : I => f.ker).map SemidirectProduct.inl := by
  ext w
  rw [mem_ker_map, Subgroup.mem_map]
  constructor
  · rintro ⟨hright, hleft⟩
    exact ⟨w.left, (Subgroup.mem_pi _).mpr fun i _ => hleft i, ext (fun _ => rfl) hright.symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨rfl, fun i => (Subgroup.mem_pi _).mp hb i (Set.mem_univ i)⟩

/-- An element `k` lies in the kernel `K` of `F_f ∘ ρ` exactly when `ρ k` has trivial block
projection and all its base coordinates lie in `ker f`. -/
theorem mem_ker_map_comp {f : B →* C} {ρ : A →* WreathProduct B Q I} {k : A} :
    k ∈ ((map f).comp ρ).ker ↔ (ρ k).right = 1 ∧ ∀ i, (ρ k).left i ∈ f.ker := by
  rw [← MonoidHom.comap_ker, Subgroup.mem_comap, mem_ker_map]

/-- For the quotient map by a normal subgroup `N` and the inclusion of a subgroup `G`, the kernel
of the composite is the intersection of `G` with the copy of `N^I` in the base group. -/
theorem ker_map_mk'_comp_subtype (G : Subgroup (WreathProduct B Q I)) (N : Subgroup B)
    [N.Normal] :
    ((map (QuotientGroup.mk' N)).comp G.subtype).ker =
      ((Subgroup.pi Set.univ fun _ : I => N).map SemidirectProduct.inl).subgroupOf G := by
  rw [← MonoidHom.comap_ker, ker_map, QuotientGroup.ker_mk', Subgroup.subgroupOf]

/-- The coordinate `c_i : K →* ker f`, `k ↦ b_i(k)`, at `i` on the kernel `K` of `F_f ∘ ρ`. -/
def kernelCoordinate (ρ : A →* WreathProduct B Q I) (f : B →* C) (i : I) :
    ((map f).comp ρ).ker →* f.ker :=
  MonoidHom.codRestrict
    ((blockCoordinate ρ i).comp (Subgroup.inclusion fun _ hk =>
      mem_blockStabilizer.mpr (by rw [(mem_ker_map_comp.mp hk).1, one_smul])))
    f.ker fun k => (mem_ker_map_comp.mp k.2).2 i

/-- `c_i(k)`, viewed in `B`, is the base coordinate of `ρ k` at `i`. -/
@[simp]
theorem coe_kernelCoordinate_apply (ρ : A →* WreathProduct B Q I) (f : B →* C) (i : I)
    (k : ((map f).comp ρ).ker) : (kernelCoordinate ρ f i k : B) = (ρ k).left i :=
  rfl

/-- If `ρ` is injective, then the coordinates `c = (c_i)` of the kernel `K` of `F_f ∘ ρ` are
jointly injective. -/
theorem pi_kernelCoordinate_injective {ρ : A →* WreathProduct B Q I} (hρ : Function.Injective ρ)
    (f : B →* C) : Function.Injective (MonoidHom.pi (kernelCoordinate ρ f)) := by
  intro k l h
  apply Subtype.ext
  apply hρ
  refine ext (fun i => congrArg Subtype.val (congrFun h i)) ?_
  rw [(mem_ker_map_comp.mp k.2).1, (mem_ker_map_comp.mp l.2).1]

/-- Conjugating an element `k` of the kernel `K` of `F_f ∘ ρ` by `a` conjugates `ρ k` by `ρ a` in
the base group. -/
theorem conj_eq_inl_of_mem_ker {f : B →* C} {ρ : A →* WreathProduct B Q I} {k : A}
    (hk : k ∈ ((map f).comp ρ).ker) (a : A) :
    ρ (a * k * a⁻¹) = SemidirectProduct.inl fun j =>
      (ρ a).left j * (ρ k).left ((ρ a).right⁻¹ • j) * ((ρ a).left j)⁻¹ := by
  rw [map_mul, map_mul, map_inv]
  exact conj_eq_inl (ρ a) (mem_ker_map_comp.mp hk).1

namespace SurjectiveOnBlockStabilizers

/-- If `ρ` satisfies the surjectivity condition and `f` is onto, then `F_f ∘ ρ` satisfies the
surjectivity condition. -/
theorem map_comp {ρ : A →* WreathProduct B Q I} (hρ : SurjectiveOnBlockStabilizers ρ)
    {f : B →* C} (hf : Function.Surjective f) : SurjectiveOnBlockStabilizers ((map f).comp ρ) := by
  intro i c
  obtain ⟨b, rfl⟩ := hf c
  obtain ⟨a, rfl⟩ := hρ i b
  have ha : (a : A) ∈ blockStabilizer ((map f).comp ρ) i := by
    simpa using mem_blockStabilizer.mp a.2
  exact ⟨⟨a, ha⟩, rfl⟩

/-- If `ρ` satisfies the surjectivity condition, then so does the inclusion of its image. -/
theorem range_subtype {ρ : A →* WreathProduct B Q I} (hρ : SurjectiveOnBlockStabilizers ρ) :
    SurjectiveOnBlockStabilizers ρ.range.subtype := by
  intro i b
  obtain ⟨a, rfl⟩ := hρ i b
  exact ⟨⟨⟨ρ a, MonoidHom.mem_range.mpr ⟨a, rfl⟩⟩,
    mem_blockStabilizer.mpr (mem_blockStabilizer.mp a.2)⟩, rfl⟩

/-- Under the surjectivity condition, each coordinate image `c_i(K)` is normal in `B`. -/
theorem normal_map_range_kernelCoordinate {ρ : A →* WreathProduct B Q I}
    (hρ : SurjectiveOnBlockStabilizers ρ) (f : B →* C) (i : I) :
    ((kernelCoordinate ρ f i).range.map f.ker.subtype).Normal := by
  refine ⟨fun h hh g => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hh
  obtain ⟨k, rfl⟩ := MonoidHom.mem_range.mp hx
  obtain ⟨a, rfl⟩ := hρ i g
  have hka : (a : A) * (k : A) * (a : A)⁻¹ ∈ ((map f).comp ρ).ker :=
    ((map f).comp ρ).normal_ker.conj_mem _ k.2 _
  refine Subgroup.mem_map.mpr
    ⟨kernelCoordinate ρ f i ⟨_, hka⟩, MonoidHom.mem_range.mpr ⟨⟨_, hka⟩, rfl⟩, ?_⟩
  show (ρ ((a : A) * (k : A) * (a : A)⁻¹)).left i =
    (ρ a).left i * (ρ k).left i * ((ρ a).left i)⁻¹
  rw [map_mul, map_mul, map_inv]
  exact conj_left_of_smul_eq (ρ a) (mem_ker_map_comp.mp k.2).1 (mem_blockStabilizer.mp a.2)

/-- Under the surjectivity condition, each coordinate image `c_i(K)` is normal in `ker f`. -/
theorem normal_range_kernelCoordinate {ρ : A →* WreathProduct B Q I}
    (hρ : SurjectiveOnBlockStabilizers ρ) (f : B →* C) (i : I) :
    (kernelCoordinate ρ f i).range.Normal := by
  have h := (hρ.normal_map_range_kernelCoordinate f i).comap f.ker.subtype
  rwa [Subgroup.comap_map_eq_self_of_injective f.ker.subtype_injective] at h

end SurjectiveOnBlockStabilizers

/-- The injective homomorphism `aK ↦ ψ(a)` from `A ⧸ K` to `W(C, Q, I)`, for `ψ = F_f ∘ ρ`, has
image `ψ(A)`. -/
theorem range_kerLift_map_comp (f : B →* C) (ρ : A →* WreathProduct B Q I) :
    (QuotientGroup.kerLift ((map f).comp ρ)).range = ((map f).comp ρ).range := by
  ext x
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨QuotientGroup.mk a, rfl⟩

/-- The block projection of `ψ(a)`, for the class `aK` in `A ⧸ K`, is `q(a)`. -/
@[simp]
theorem right_kerLift_mk (f : B →* C) (ρ : A →* WreathProduct B Q I) (a : A) :
    (QuotientGroup.kerLift ((map f).comp ρ) (QuotientGroup.mk a)).right = (ρ a).right :=
  rfl

end WreathProduct

end Erdos1162
