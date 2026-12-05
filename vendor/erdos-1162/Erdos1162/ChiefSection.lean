module

public import Erdos1162.Socle
public import Erdos1162.TransitiveConstituent
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Chief sections bounded by `B`

A group `G` has chief sections bounded by `B` when every chief factor of every finite subgroup of
`G` has at most `B` elements: for every finite subgroup `K ≤ G`, every normal subgroup `L` of `K`
and every minimal normal subgroup `M` of `K / L`, `|M| ≤ B`. Finiteness of `G` is not required.
Equivalently, `|M| ≤ B` for every finite group `K` with an injective homomorphism `K → G`, every
surjective homomorphism `K → Q` and every minimal normal subgroup `M` of `Q`.

The bound bounds the minimal normal subgroups of a finite `G`, and it passes to groups embedding
into `G` and to surjective images of a finite `G`. A group embedding into a product of finitely
many finite groups of order at most `B` has chief sections bounded by `B`: the kernels of the
first coordinates form a normal series whose factors embed into single factors, and a minimal
normal subgroup of a quotient meets trivially the image of the first term of the series not
containing it. In particular a subgroup `H ≤ S_n` under the orbit cutoff for `(T, H)` has chief
sections bounded by `T!`, through its simultaneous restriction to its transitive constituents.
-/

@[expose] public section

universe u

namespace Erdos1162

variable {G : Type u} [Group G] {B : ℕ}

variable (G) in
/-- `G` has chief sections bounded by `B`: for every finite subgroup `K ≤ G`, every normal subgroup
`L` of `K` and every minimal normal subgroup `M` of `K / L`, `|M| ≤ B`. That is, every chief
factor of every finite subgroup of `G` has at most `B` elements. -/
def HasChiefSectionsBoundedBy (B : ℕ) : Prop :=
  ∀ (K : Subgroup G) [Finite K] (L : Subgroup K) [L.Normal] (M : Subgroup (K ⧸ L)),
    IsMinimalNormal M → Nat.card M ≤ B

/-- If `G` has chief sections bounded by `B`, then `|M| ≤ B` for every finite group `K`, every
injective homomorphism `K → G`, every surjective homomorphism `K → Q` and every minimal normal
subgroup `M` of `Q`. -/
theorem HasChiefSectionsBoundedBy.card_le (h : HasChiefSectionsBoundedBy G B) {K Q : Type*}
    [Group K] [Finite K] [Group Q] (e : K →* G) (he : Function.Injective e) (f : K →* Q)
    (hf : Function.Surjective f) {M : Subgroup Q} (hM : IsMinimalNormal M) : Nat.card M ≤ B := by
  let ι : K ≃* e.range := MonoidHom.ofInjective he
  have : Finite e.range := Finite.of_equiv K ι
  let ψ : e.range →* Q := f.comp (ι.symm : e.range →* K)
  let θ : e.range ⧸ ψ.ker ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective ψ (hf.comp ι.symm.surjective)
  have hM' := h e.range ψ.ker (M.map (θ.symm : Q →* e.range ⧸ ψ.ker)) (hM.map_mulEquiv θ.symm)
  rwa [Subgroup.card_map_of_injective θ.symm.injective] at hM'

/-- A group whose chief sections are bounded by `B` in the sense of embeddings and surjections, for
finite groups in the universe of `G`, has chief sections bounded by `B`. -/
theorem HasChiefSectionsBoundedBy.of_card_le
    (h : ∀ (K Q : Type u) [Group K] [Finite K] [Group Q] (e : K →* G),
      Function.Injective e → ∀ f : K →* Q, Function.Surjective f →
        ∀ M : Subgroup Q, IsMinimalNormal M → Nat.card M ≤ B) :
    HasChiefSectionsBoundedBy G B :=
  fun K _ L _ M hM => h K (K ⧸ L) K.subtype K.subtype_injective (QuotientGroup.mk' L)
    (QuotientGroup.mk'_surjective L) M hM

/-- If a finite group `G` has chief sections bounded by `B`, every minimal normal subgroup of `G`
has at most `B` elements. -/
theorem HasChiefSectionsBoundedBy.card_le_of_finite [Finite G]
    (h : HasChiefSectionsBoundedBy G B) {M : Subgroup G} (hM : IsMinimalNormal M) :
    Nat.card M ≤ B :=
  h.card_le (MonoidHom.id G) Function.injective_id (MonoidHom.id G) Function.surjective_id hM

/-- If `G` has chief sections bounded by `B` and `e : K → G` is injective, then `K` has chief
sections bounded by `B`. -/
theorem HasChiefSectionsBoundedBy.of_injective {K : Type*} [Group K]
    (h : HasChiefSectionsBoundedBy G B) (e : K →* G) (he : Function.Injective e) :
    HasChiefSectionsBoundedBy K B :=
  fun K' _ L _ _ hM => h.card_le (e.comp K'.subtype) (he.comp K'.subtype_injective)
    (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L) hM

/-- If a finite group `G` has chief sections bounded by `B` and `f : G → Q` is surjective, then
`Q` has chief sections bounded by `B`. -/
theorem HasChiefSectionsBoundedBy.of_surjective [Finite G] {Q : Type*} [Group Q]
    (h : HasChiefSectionsBoundedBy G B) (f : G →* Q) (hf : Function.Surjective f) :
    HasChiefSectionsBoundedBy Q B := by
  intro K _ L _ M hM
  let g : K.comap f →* K := (f.comp (K.comap f).subtype).codRestrict K fun p => p.2
  have hg : Function.Surjective g := fun k => by
    obtain ⟨x, hx⟩ := hf k
    exact ⟨⟨x, show f x ∈ K from hx ▸ k.2⟩, Subtype.ext hx⟩
  exact h.card_le (K.comap f).subtype (K.comap f).subtype_injective ((QuotientGroup.mk' L).comp g)
    ((QuotientGroup.mk'_surjective L).comp hg) hM

/-- The bound for a finite group `K` embedding into a product of finitely many finite groups of
order at most `B`: every minimal normal subgroup of a surjective image of `K` has at most `B`
elements. -/
private theorem card_le_of_injective_pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (hB : ∀ i, Nat.card (F i) ≤ B) {K Q : Type*}
    [Group K] [Finite K] [Group Q] (ψ : K →* ∀ i, F i) (hψ : Function.Injective ψ) (π : K →* Q)
    (hπ : Function.Surjective π) {M : Subgroup Q} (hM : IsMinimalNormal M) : Nat.card M ≤ B := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Finite Q := Finite.of_surjective π hπ
  -- `A s` is the normal subgroup of `K` on which the coordinates in `s` are trivial.
  let A (s : Set ι) : Subgroup K := (Subgroup.pi s fun _ => ⊥).comap ψ
  have hA {s : Set ι} {k : K} : k ∈ A s ↔ ∀ i ∈ s, ψ k i = 1 := by
    simp [A, Subgroup.mem_pi]
  have hAn (s : Set ι) : (A s).Normal :=
    ⟨fun k hk g => hA.mpr fun j hj => by simp [hA.mp hk j hj]⟩
  -- Find a step `A s ≥ A (insert i s)` whose images enclose `M` and do not contain `M`.
  have key (S : Finset ι) (hS : ¬M ≤ (A S).map π) :
      ∃ (s : Set ι) (i : ι), M ≤ (A s).map π ∧ ¬M ≤ (A (insert i s)).map π := by
    induction S using Finset.induction_on with
    | empty =>
      refine absurd (fun q _ => ?_) hS
      obtain ⟨k, rfl⟩ := hπ q
      exact ⟨k, hA.mpr (by simp), rfl⟩
    | insert i S _ ih =>
      by_cases hMS : M ≤ (A S).map π
      · exact ⟨S, i, hMS, by simpa using hS⟩
      · exact ih hMS
  have huniv : ¬M ≤ (A (Finset.univ : Finset ι)).map π := by
    refine fun hle => hM.ne_bot (eq_bot_iff.mpr (hle.trans ?_))
    rintro _ ⟨k, hk, rfl⟩
    have : k = 1 := hψ (funext fun i => by simpa using hA.mp hk i (by simp))
    subst this
    simp
  obtain ⟨s, i, hs, hns⟩ := key _ huniv
  have : M.Normal := hM.normal
  have : ((A (insert i s)).map π).Normal := (hAn _).map π hπ
  have hdisj : M ⊓ (A (insert i s)).map π = ⊥ := by
    by_contra hne
    exact hns (inf_eq_left.mp (hM.eq_of_le inferInstance hne inf_le_left))
  -- The image of `A s` over the image of `A (insert i s)` is no larger than `A s / A (insert i s)`,
  -- which embeds into `F i`.
  let χ : A s →* F i := (Pi.evalMonoidHom F i).comp (ψ.comp (A s).subtype)
  have hχ : χ.ker ≤ (A (insert i s)).subgroupOf (A s) := by
    intro x hx
    refine Subgroup.mem_subgroupOf.mpr (hA.mpr fun j hj => ?_)
    rcases hj with rfl | hj
    · exact MonoidHom.mem_ker.mp hx
    · exact hA.mp x.2 j hj
  have hmap : ((A (insert i s)).subgroupOf (A s)).map (π.subgroupMap (A s)) ≤
      ((A (insert i s)).map π).subgroupOf ((A s).map π) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_subgroupOf.mpr ⟨x, Subgroup.mem_subgroupOf.mp hx, rfl⟩
  calc Nat.card M = ((A (insert i s)).map π).relIndex M := by
        rw [← Subgroup.inf_relIndex_right, inf_comm, hdisj, Subgroup.relIndex_bot_left]
    _ ≤ ((A (insert i s)).map π).relIndex ((A s).map π) :=
        Subgroup.relIndex_le_of_le_right hs Subgroup.index_ne_zero_of_finite
    _ ≤ (A (insert i s)).relIndex (A s) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          ((Subgroup.index_dvd_of_le hmap).trans
            (Subgroup.index_map_dvd _ (π.subgroupMap_surjective (A s))))
    _ ≤ χ.ker.index :=
        Nat.le_of_dvd (by rw [Subgroup.index_ker]; exact Nat.card_pos) (Subgroup.index_dvd_of_le hχ)
    _ = Nat.card χ.range := Subgroup.index_ker χ
    _ ≤ Nat.card (F i) := Subgroup.card_le_card_group _
    _ ≤ B := hB i

/-- A group with an injective homomorphism into a product of finitely many finite groups of order
at most `B` has chief sections bounded by `B`. -/
theorem hasChiefSectionsBoundedBy_of_injective_pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (hB : ∀ i, Nat.card (F i) ≤ B) (φ : G →* ∀ i, F i)
    (hφ : Function.Injective φ) : HasChiefSectionsBoundedBy G B :=
  fun K _ L _ _ hM => card_le_of_injective_pi hB (φ.comp K.subtype) (hφ.comp K.subtype_injective)
    (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L) hM

/-- Under the orbit cutoff for `(T, H)`, a subgroup `H ≤ S_n` has chief sections bounded by
`T!`. -/
theorem hasChiefSectionsBoundedBy_of_hasOrbitCutoff {n T : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} (hT : HasOrbitCutoff T H) :
    HasChiefSectionsBoundedBy H T.factorial :=
  hasChiefSectionsBoundedBy_of_injective_pi (card_transitiveConstituent_le_factorial hT)
    (simultaneousRestriction H (Fin n)) simultaneousRestriction_injective

end Erdos1162
