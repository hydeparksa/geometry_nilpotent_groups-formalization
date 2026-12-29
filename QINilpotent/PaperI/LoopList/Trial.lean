module

public import QINilpotent.PaperI.LoopList.Centred
public import QINilpotent.PaperI.LoopDefect.Drift
public import QINilpotent.PaperI.LoopRows.Coordinates

/-! Additional data retained with a system when both markings have been fixed. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [AddCommGroup U] [Module ℝ U]

def SplitLinear (μ : Measure Ω) (T : Triple U ℝ) (A : Coefficients Ω U)
    (y : Dual ℝ U) (τ : U →ₗ[ℝ] Dual ℝ U) :=
  ∀ᵐ ω ∂μ, ∃ l : Dual ℝ U, (∀ x, A.lower x ω = l x) ∧ (∀ x ∈ T.first, l x = 0) ∧
    ∀ x, A.l ω x = τ x A.i + τ x (A.v ω) / 2 + y x + l x

structure Trial (S : Action G (Hilbert μ)) (e : ExpChart G L) (w : ι → L)
    (m : ι → U) (y : ι → Dual ℝ U) (T : Triple U ℝ) (f : Dual ℝ U → G → Hilbert μ)
    (k : U → G → ℝ≥0∞ → ℝ) extends System S e w m T f where
  marking : Marking R e w m
  secondary : ∀ x g p, size p ((R.second x).field g) = k x g p
  terms : ∃ τ : U →ₗ[ℝ] Dual ℝ U, ∀ j, SplitLinear μ T (B j) (y j) τ

end QINilpotent.PaperI.Loops
