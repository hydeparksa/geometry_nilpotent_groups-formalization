module

public import QINilpotent.PaperII.OrbitForms.Leaves

/-! Comparison with the common projection forces the same label
on all good leaves. The tangents at all horizontal blocks inherit
its annihilating forms. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit
open Horizon

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {f g : E → G} {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {J : Subgroup (V ≃ₗ[ℝ] V)} {d : ℕ} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsAddHaarMeasure ν]
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}
variable {A : V →ₗ[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {ι : Type*} {P : ι → Submodule ℝ V}
    {R S : Submodule ℝ V} {u : E → V} {a : V ≃ₗ[ℝ] V}

theorem global [Countable ι] (vol : Measure G) [IsHaarMeasure vol]
    (ν : Measure E) [IsAddHaarMeasure ν] (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (p : Flat e i T) (j : Function.Injective T) (n : 2 ≤ finrank ℝ E)
    (r : ∀ z, T z ∈ R) (q : PolarGroup (fullGroup H.horizontal))
    (s : Separated (finrank ℝ E) (fullGroup H.horizontal) P) (c : Cover (fullGroup H.horizontal) R P) :
    ∃ b, ∀ᵐ x ∂vol, ∀ᵐ z ∂ν, Carries (fullGroup H.horizontal) (P b)
      (fderiv ℝ (first H B T x) z) := by
  obtain ⟨_,l⟩ := uniform H hf p
  have t : ∀ᵐ x ∂vol, ∃ b, ∀ᵐ z ∂ν, Carries (fullGroup H.horizontal) (P b)
      (fderiv ℝ (first H B T x) z) := by
    filter_upwards [good_leaves H vol ν hf hi p] with x h
    exact selection (l x) (approximates H hf hi p j x) n q s (h.frame j r c)
  obtain ⟨u,h⟩ := Horizon.conclusion H ν hf hi p j
  obtain ⟨x,b,z⟩ := t.exists
  refine ⟨b,?_⟩
  filter_upwards [t] with y w
  obtain ⟨a,m⟩ := w
  have e : b = a := supported_unique q s h.rank (h.transfer y _)
    (fun α f => h.transfer x _ (supported z α f)) m
  exact e.symm ▸ m

omit [BorelSpace G] [SecondCountableTopology G] in
theorem supported_at_block (hf : LipschitzWith k B) (p : Flat e i T)
    (m : blockAt H.horizontal B x a.toLinearMap)
    (t : ∀ᵐ y ∂vol, ∀ᵐ z ∂ν, Carries J S (fderiv ℝ (first H B T y) z)) :
    Supported J S (WeakMinor.null ν ((operator a).comp T) d) := by
  intro α q
  have z : Dense {y | α ∈ WeakMinor.null ν (first H B T y) d} := by
    apply Measure.dense_of_ae (μ := vol)
    filter_upwards [t] with y h
    exact supported h α q
  apply mem_null.mpr
  filter_upwards with y w
  rw [minor,ContinuousLinearMap.fderiv]
  exact at_block hf p m z w

end QINilpotent.PaperII.OrbitForms
