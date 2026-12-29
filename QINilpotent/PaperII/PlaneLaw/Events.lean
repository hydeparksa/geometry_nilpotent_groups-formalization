module

public import QINilpotent.PaperII.PlaneLaw.Restriction

/-! Writing the test on a projection event as a set integral. -/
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

omit [IsAddHaarMeasure μ] in
theorem event_iff (m : MeasurableSet K) :
    weakClosed μ (fun z => (entry f ⁻¹' K).indicator (1 : E → ℝ) z •
      α.compContinuousLinearMap (fderiv ℝ f z)) ↔
    ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v : Fin (d+1) → E,
      ∫ x in entry f ⁻¹' K, probe f χ v α x ∂μ = 0 := by
  have t (χ : E → ℝ) (v : Fin (d+1) → E) :
      (∫ x, wedge (fderiv ℝ χ x) ((entry f ⁻¹' K).indicator (1 : E → ℝ) x •
        α.compContinuousLinearMap (fderiv ℝ f x)) v ∂μ) =
      ∫ x in entry f ⁻¹' K, probe f χ v α x ∂μ := by
    rw [← integral_indicator (m.preimage (measurable_entry f))]
    apply integral_congr_ae
    filter_upwards with x
    rw [wedge_smul_right,_root_.smul_apply]
    by_cases h : x ∈ entry f ⁻¹' K
    · rw [indicator_of_mem h,indicator_of_mem h,Pi.one_apply,one_smul]; rfl
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_smul]
  simp only [weakClosed,t]

theorem tested_event (l : LipschitzWith k f) (w : β ∈ Chart.tested μ l d) (m : MeasurableSet K)
    (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) (v : Fin (d+1) → E) :
    ∫ x in entry f ⁻¹' K, probe f χ v β x ∂μ = 0 :=
  (event_iff m).mp ((Chart.tested_iff l).mp w _ m) χ c p v

end QINilpotent.PaperII.PlaneTest
