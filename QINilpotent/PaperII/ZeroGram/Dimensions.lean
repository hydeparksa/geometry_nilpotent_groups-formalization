module

public import QINilpotent.PaperII.ZeroGram.Count

/-! A level has one dimension per non-zero weight and one further dimension per simple neighbour. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀
variable (p : Profile d.matrix s₀.present a R₁) (g : Neighbours R₁ N₁)

theorem count_subset {F : Finset (Option ι → ℤ)}
    (k : ∀ i ∈ F, i none = (n:ℤ)+1)
    (u : ∀ b, b none = (n:ℤ)+1 → s₀.present b → b ∈ F)
    (v : ∀ i ∈ F, s₀.present i ∧ Serre.RealDegree d.matrix i) :
    finrank ℝ (s₀.level n) = F.card := by
  rw [s₀.count (r := fun i : F => i.val) (fun i => k _ i.property) Subtype.val_injective
    (fun b l h => ⟨⟨b,u b l h⟩,rfl⟩)]
  have t (i : F) : finrank ℝ (s₀.fibre i.val) = 1 :=
    (v _ i.property).elim fun h j => s₀.line_of_real h j
  simp [t]

include p g in
theorem level_dimension (k : a none = (n:ℤ)+1) (u : s₀.Detected a) (l : 0 ∉ R₁) :
    finrank ℝ (s₀.level n) = N₁.card + R₁.card := by
  let R := insert 0 R₁
  let r : R → Option ι → ℤ := fun i => offset a i.val
  have t : ∀ b, b none = (n:ℤ)+1 → s₀.present b → ∃ i, r i = b := by
    intro b e h
    obtain ⟨v,rfl⟩ := offset_exists (e.trans k.symm)
    exact ⟨⟨v,Finset.mem_insert.mpr (p.upper h)⟩,rfl⟩
  rw [s₀.count (r := r) (fun i => (offset_none _ _).trans k)
    ((offset_injective a).comp Subtype.val_injective) t]
  have eq : (∑ i : R, finrank ℝ (s₀.fibre (r i))) = ∑ i ∈ R,
      finrank ℝ (s₀.fibre (offset a i)) :=
    Finset.sum_attach R (fun i => finrank ℝ (s₀.fibre (offset a i)))
  rw [eq,show R = insert 0 R₁ from rfl,Finset.sum_insert l,offset_zero,s₀.zero_dimension p g u]
  congr 1
  calc
    _ = ∑ _i ∈ R₁, 1 := Finset.sum_congr rfl fun i h =>
      s₀.line_of_real (p.lower _ h) (p.real (p.lower _ h) (fun t => l (t ▸ h)))
    _ = _ := by simp

theorem dimension_on_face (n : ℕ) :
    finrank ℝ (stratum e (i.comp d.face.subtype) n) = finrank ℝ (s₀.level n) := by
  rw [← LinearEquiv.finrank_map_eq m.map (s₀.level n),level,
    Submodule.map_comap_eq_of_surjective (f := m.map.toLinearMap) m.map.surjective]

end Spectrum

end QINilpotent.PaperII.Higher
