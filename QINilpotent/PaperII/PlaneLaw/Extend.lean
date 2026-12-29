module

public import QINilpotent.PaperII.PlaneLaw.Density

/-! From pointwise spanning on derivative planes to the full weighted law. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}
variable {f : E → V} {k : ℝ≥0} {β : Form V d}
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {χ : E → ℝ} {v : Fin (d+1) → E} {x : E}
variable {ε : ℝ} {D : Set E}
variable [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [MeasurableSpace V] [BorelSpace V] {K : Set (V →L[ℝ] V)}

open TopologicalSpace

theorem approximate (l : LipschitzWith k f) (s : 0 < ε) (m : MeasurableSet K)
    (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) (v : Fin (d+1) → E)
    (a : ∀ᵐ x ∂μ, ∃ β ∈ Chart.tested μ l d, (α - β).compContinuousLinearMap (entry f x) = 0) :
    ‖∫ x in entry f ⁻¹' K, probe f χ v α x ∂μ‖ ≤
      ε * ∫ x in entry f ⁻¹' K, cost k χ v x ∂μ := by
  let W := Chart.tested μ l d
  let β (i) := (denseSeq W i).val
  refine partition_bound (probe_int l c p _ _) (cost_int _ c p _) (measurable_entry f) m
    (fun i => closeTo α (β i) ε) (fun i => (close_open _ _ _).measurableSet)
    (a.mono fun _ t => close_exists s t) ?_
  intro i T r t
  exact error l c p (t.preimage (measurable_entry f)) (fun _ z => r z)
    (tested_event l (denseSeq W i).property t c p v)

theorem extend_test (l : LipschitzWith k f)
    (a : ∀ᵐ x ∂μ, ∃ β ∈ Chart.tested μ l d, (α - β).compContinuousLinearMap (entry f x) = 0) :
    α ∈ Chart.tested μ l d := by
  rw [Chart.tested_iff l]
  intro K m
  rw [event_iff m]
  intro χ c p v
  let C := ∫ x in entry f ⁻¹' K, cost k χ v x ∂μ
  have t : Tendsto (fun r : ℝ => r*C) (𝓝[>] 0) (𝓝 0) := by
    have m : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using m.mul_const C
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with r hr using approximate l hr m c p v a

end QINilpotent.PaperII.PlaneTest
