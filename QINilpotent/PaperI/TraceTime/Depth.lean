module

public import QINilpotent.PaperI.TraceTime.Choice

/-! The height to be improved dominates the mixed exponent and twice the fresh time exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}


noncomputable def time (Z : L) := threshold (RayPower e (costs E.u (E.mark Z)) Z)

noncomputable def depth (B : Submodule ℝ U) (Z : L) :=
  max (E.exponent B (mixed T B)) (2*E.time Z)

theorem mixed_le (B : Submodule ℝ U) (Z : L) : E.exponent B (mixed T B) ≤ E.depth B Z :=
  le_max_left _ _

theorem time_le (B : Submodule ℝ U) (Z : L) : 2*E.time Z ≤ E.depth B Z :=
  le_max_right _ _

theorem depth_nonneg (B : Submodule ℝ U) (Z : L) : 0 ≤ E.depth B Z :=
  (E.nonneg _ _).trans (E.mixed_le B Z)

theorem time_nonneg (Z : L) : 0 ≤ E.time Z :=
  (ray_height zero_le_one (E.raw _ Z)).nonneg

theorem depth_le (B : Submodule ℝ U) (hZ : Z ∈ derived e E.N) : E.depth B Z ≤ 1 := by
  apply max_le (E.at_most_one _ _)
  have he : E.time Z ≤ 1/2 := Height.le (by norm_num) (E.raw_derived hZ _)
  linarith

theorem inflated (hZ : Z ∈ derived e E.N) (hr : E.time Z < r)
    (i : ι) (t : ℝ) (ht : 1 - (f.w i:ℝ)/2 + r/2 < t) :
    RayPower e (E.k (f.e i)) Z t := by
  have hn := (E.time_nonneg _).trans hr.le
  refine E.kappa Z hZ (min r (1/2)) ⟨le_min hn (by norm_num),min_le_right _ _⟩ ?_ i t ?_
  · rcases le_total r (1/2) with h|h
    · rw [min_eq_left h]
      exact (ray_height zero_le_one (E.raw _ Z)).above hr
    rw [min_eq_right h]
    exact E.raw_derived hZ _
  linarith [min_le_left r (1/2)]

end Source

end QINilpotent.PaperI.Traces
