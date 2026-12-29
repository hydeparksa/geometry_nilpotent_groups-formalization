module

public import QINilpotent.PaperI.MovingLaw.Shift
public import QINilpotent.PaperI.MovingChoice.Theorem

/-! Push the smooth free probability to the orbit, retaining the freedom to move the initial point. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsMulRightInvariant μ]

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω]
    (T : Hull.Motion G Ω) (ρ : W.G →* G) (χ : Mollifier W.e μ)

noncomputable def orbitLaw (r : ℝ) (ω : Ω) : ProbabilityMeasure Ω :=
  (density μ χ).map (fun y => T.act (ρ (W.D.δ r y)) ω)

variable {ρ} (hc : Continuous ρ)

omit [IsMulRightInvariant μ] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
include hc in
theorem orbitLaw_apply {r : ℝ} (hr : 0 < r) (ω : Ω) (f : C(Ω,ℝ)) :
    (∫ x, f x ∂(orbitLaw W μ T ρ χ r ω : Measure Ω)) =
      test μ χ.test (fun y => f (T.act (ρ (W.D.δ r y)) ω)) := by
  have c : Continuous (fun y => T.act (ρ (W.D.δ r y)) ω) :=
    (T.orbit ω).comp (hc.comp (W.D.continuous hr))
  rw [orbitLaw,ProbabilityMeasure.toMeasure_map,integral_map
    c.aemeasurable f.continuous.aestronglyMeasurable,density_apply]

variable {W μ} {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) (pos : ∀ i, 0 < R i)

omit [MeasurableSpace W.G] [BorelSpace W.G] in
include hr pos in
theorem contracts (x : W.G) :
    Tendsto (fun i => (W.D.δ (R i)).symm x) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have eq (i : ℕ) : dist ((W.D.δ (R i)).symm x) 1 = (R i)⁻¹ * dist x 1 := by
    rw [← inv_mul_cancel_left₀ (pos i).ne' (dist ((W.D.δ (R i)).symm x) 1),
      ← W.D.scale (pos i),MulEquiv.apply_symm_apply,map_one]
  simp_rw [eq]
  simpa only [zero_mul,Pi.inv_apply] using hr.inv_tendsto_atTop.mul_const (dist x 1)

end QINilpotent.PaperI.Moving
