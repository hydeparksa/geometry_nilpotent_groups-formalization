module

public import QINilpotent.PaperII.FiveFaces.Planes

/-! The spin and primitive cases. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table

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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 3)}
    {a₀ : Option (Fin 3) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 3)} {a b : Option (Fin 3) → ℤ} {o l : (Fin 3)} {z w : W} {P : Submodule ℝ W}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem caseB (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = bThree) :
    Row s₀ f.top bThree ![0,0,1] ![1,0,0] 0 midB 8 7 := by
  have t := s₀.nonzeroB f r₀ q
  have u := s₀.rowB1 q
  have v := s₀.rowB2 f q t
  have g : d.label = ![0,0,1] := d.read_marks q (by decide)
  exact ⟨q,g,t,s₀.horizontal_module f g,
    s₀.internal_module (w₁ := ![1,1,1]) v (by rw [q]; exact labelB),
    d.dim_first.trans u.1,v.dimension,s₀.presentB f r₀ q t⟩

theorem caseC (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = cThree) :
    Row s₀ f.top cThree ![0,1,0] ![2,0,0] (midC 1) (midC 2) 14 21 := by
  have t := s₀.nonzeroC f r₀ q
  have u := s₀.rowC1 f q
  have v := s₀.rowC2 f q t
  have g : d.label = ![0,1,0] := d.read_marks q (by decide)
  exact ⟨q,g,t,s₀.horizontal_module f g,
    s₀.internal_module (w₁ := ![2,2,1]) v (by rw [q]; exact labelC),
    d.dim_first.trans u.dimension,v.dimension,s₀.presentC f r₀ q t⟩

end Spectrum

end QINilpotent.PaperII.Higher
