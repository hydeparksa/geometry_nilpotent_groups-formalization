module

public import QINilpotent.PaperII.FaceQuotient.Coverage

/-! A graded map from the universal presentation to the orthogonal model, with the simple operators fixed. -/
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
open Serre
namespace Spectrum
variable (s₀ : Spectrum d m)

structure FaceMap (s₀ : Spectrum d m) (x : V) where
  map : Positive ℝ d.matrix →ₗ[ℝ] W
  top : map (gen ℝ d.matrix none) = s₀.embed x
  onto : ∀ n : ℕ, (layer ℝ d.matrix none ((n:ℤ)+1)).map map = s₀.level n
  graded : ∀ ⦃a⦄, 0 < a none → ∀ ⦃v⦄, v ∈ slice ℝ d.matrix a → map v ∈ s₀.fibre a
  action : ∀ ⦃k : ℤ⦄, 0 < k → ∀ ⦃v⦄, v ∈ layer ℝ d.matrix none k → ∀ o,
    map ⁅gen ℝ d.matrix (some o),v⁆ = s₀.down o (map v)
  bracket : ∀ ⦃u⦄, u ∈ layer ℝ d.matrix none 1 → ∀ ⦃v⦄, v ∈ layer ℝ d.matrix none 1 →
    map ⁅u,v⁆ = s₀.product (map u) (map v)

include s₀

theorem graded_map {F : Positive ℝ d.matrix →ₗ[ℝ] W}
    (t : ∀ n : ℕ, (layer ℝ d.matrix none ((n:ℤ)+1)).map F = s₀.level n)
    (j : 0 < a none) {v : Positive ℝ d.matrix} (p : v ∈ slice ℝ d.matrix a)
    (k : ∀ Z : T, m.infinitesimal Z.val (m.map (F v)) =
      ((a none : ℝ) * μ Z - d.loss a Z) • m.map (F v)) : F v ∈ s₀.fibre a := by
  obtain ⟨n,h⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  apply s₀.identify h
  · rw [← t]
    exact ⟨v,slice_layer p h,rfl⟩
  apply mem_weight_rep.mpr
  intro Z
  apply m.map.injective
  rw [intertwined,map_smul]
  exact k Z

end Spectrum

end QINilpotent.PaperII.Higher
