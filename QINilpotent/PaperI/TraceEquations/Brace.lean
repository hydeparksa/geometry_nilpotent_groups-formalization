module

public import QINilpotent.PaperI.TracePairs.Tensor

/-! At any height above two the error in the first equation is affordable on every letter of exponent at most one. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    (m : Measured σ R (Coordinates.frame f) (fee f 1))
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {D q : ℝ} (t₀ : Shrinks σ e D q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable [FiniteDimensional ℝ U] (hf : Boxes μ σ 1 R.f)
    (I : Letter e σ S Z a) (h : Equations R e Z A)
    {z : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U} (terms : SplitLinear μ T A z τ)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : 2 < d)

include m hf I h terms ha ha' hd t₀ law hν

theorem error_high : Paid e ν σ μ (d-a) (R.error A) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  have line := spatial_line h I m hf zero_le_one ha
    (fun i j k h => (fee_total f zero_le_one i j k h).trans (by linarith : 2*1 ≤ b))
    (fun i => by linarith [fee_le f zero_le_one i]) (by linarith)
  have inc : Paid e ν σ μ (d-a) (density (Coordinates.frame f) R A) :=
    .of_varies (density_varies _ h) (line.strict ν law _ (sub_lt_sub_right hb' a) _).high
  have area := paid_full I h t₀ law hν hf ha le_rfl
    (fun l => ray_of_box I ((hf.map l).cost (R.first.map l)) ha (by positivity)
      (by rw [mul_div_cancel₀ _ ha.ne'])) (show a ≤ d by linarith) (by linarith) τ
  exact spatial_error h terms t₀ law hν area inc hf zero_le_one (by linarith)

end QINilpotent.PaperI.Traces
