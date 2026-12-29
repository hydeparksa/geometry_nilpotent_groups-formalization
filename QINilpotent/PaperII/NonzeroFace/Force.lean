module

public import QINilpotent.PaperII.NonzeroFace.Weights

/-! Two full-support losses force an internal root if the bracket vanishes. A whole face is immediate. -/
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

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem forced_root (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    {u v : ι → ℤ} (t : s₀.level 1 = ⊥) (h : s₀.present (tuple 1 u))
    (k : s₀.present (tuple 1 v)) (p : ∀ i, 0 < tuple 1 u i)
    (q : ∀ i, 0 < tuple 1 v i) (n : tuple 1 u ≠ tuple 1 v) :
    d.Hits (tuple 0 u) := by
  have g : d.loss (tuple 1 u) ≠ d.loss (tuple 1 v) := by
    intro e
    apply d.distinct (a := tuple 1 u) (b₁ := tuple 1 v) rfl n
    rw [Listing.character,Listing.character,e]
    rfl
  have w := f.two_full r₀ d.subset (s₀.commutes_of_zero t) d.marked (mem_range_self _)
    (d.loss_full p) (s₀.horizontal_weight rfl h) (d.loss_full q) (s₀.horizontal_weight rfl k) g
  rw [Listing.Hits,Listing.character,tuple_none,Int.cast_zero,zero_smul,zero_sub]
  exact w

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
  [SecondCountableTopology G] in
theorem whole_nonzero (r₀ : Reduction.Reduced H vol B)
    (t : Set.range d.root = nodes (fullGroup H.horizontal) Y) : s₀.level 1 ≠ ⊥ := by
  intro b
  apply (s₀.commutes_of_zero b).proper r₀.third
  rw [Listing.face,t,d.whole]

end Spectrum

end QINilpotent.PaperII.Higher
