module

public import QINilpotent.PaperII.Pairs.Monomial

/-! Paper II §5, red:compact in the adapted horizontal frame.
The derived algebra must contain a non-zero symmetric direction. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

theorem red_compact (p : PolarGroup (fullGroup H.horizontal)) (f : H.tensor.first = ⊥)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal μ B)
    (irr : irreducibleBlocks H.horizontal μ B) :
    derived (alg (fullGroup H.horizontal)) ⊓ symmetric V ≠ ⊥ := by
  intro h
  obtain ⟨T,l⟩ := lines p h f nz n irr
  obtain ⟨α,β,x,y,k,top⟩ := single l nz n irr
  exact failure n (Two.red_two μ (k.plane l top) f (k.monomial l top))

end QINilpotent.PaperII.Pairs
