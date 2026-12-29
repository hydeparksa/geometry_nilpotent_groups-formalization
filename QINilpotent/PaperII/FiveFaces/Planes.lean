module

public import QINilpotent.PaperII.FiveFaces.Row

/-! The two adjoint plane cases and the seven-dimensional horizontal plane case. -/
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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)}
    {a₀ : Option (Fin 2) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 2)} {a b : Option (Fin 2) → ℤ} {o l : (Fin 2)} {z w : W} {P : Submodule ℝ W}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem caseA (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = aTwo) :
    Row s₀ f.top aTwo ![1,1] ![1,1] (midA 1) (midA 2) 8 8 := by
  have t := s₀.nonzeroA f r₀ q
  have u := s₀.rowA1 f q
  have v := s₀.rowA2 f q t
  have g : d.label = ![1,1] := d.read_marks q (by decide)
  exact ⟨q,g,t,s₀.horizontal_module f g,
    s₀.internal_module (w₁ := ![1,1]) v (by rw [q]; exact labelA),
    d.dim_first.trans u.dimension,v.dimension,s₀.presentA f r₀ q t⟩

theorem caseS (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = gShort) (w : Set.range d.root = nodes (fullGroup H.horizontal) Y) :
    Row s₀ f.top gShort ![1,0] ![1,0] (midS 1) (midS 2) 7 7 := by
  have t := s₀.whole_nonzero r₀ w
  have u := s₀.rowS1 f q
  have v := s₀.rowS2 f q t
  have g : d.label = ![1,0] := d.read_marks q (by decide)
  exact ⟨q,g,t,s₀.horizontal_module f g,
    s₀.internal_module (w₁ := ![2,1]) v (by rw [q]; exact labelS),
    d.dim_first.trans u.dimension,v.dimension,s₀.presentS f r₀ q t⟩

theorem caseL (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = gLong) (w : Set.range d.root = nodes (fullGroup H.horizontal) Y) :
    Row s₀ f.top gLong ![0,1] ![0,1] (midL 1) (midL 2) 14 14 := by
  have t := s₀.whole_nonzero r₀ w
  have u := s₀.rowL1 f q
  have v := s₀.rowL2 f q t
  have g : d.label = ![0,1] := d.read_marks q (by decide)
  exact ⟨q,g,t,s₀.horizontal_module f g,
    s₀.internal_module (w₁ := ![3,2]) v (by rw [q]; exact labelL),
    d.dim_first.trans u.dimension,v.dimension,s₀.presentL f r₀ q t⟩

end Spectrum

end QINilpotent.PaperII.Higher
