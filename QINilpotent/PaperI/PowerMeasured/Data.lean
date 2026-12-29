module

public import QINilpotent.PaperI.PowerMeasured.Source

/-! All scalar measurements of a vector tensor share the first increment. No non-triviality of the space of measurements is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}
variable {f : Flag.Frame t κ} {w : ι → ℚ} {σ : DyadicLaw G} {a : ι → ℝ}

structure Measured (S : Action G (Hilbert μ)) (e : ExpChart G L) (X : ι → L) (x : ι → U)
    (t : Triple U Z) (u : Dual ℝ U → G → Hilbert μ) where
  scalar : Dual ℝ Z → Triple U ℝ
  eval : ∀ l p q r, (scalar l).T p q r = l (t.T p q r)
  sys : ∀ l, System S e X x (scalar l) u

namespace Measured
variable (M : Measured S e X x t u)
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G)

noncomputable def source := (M.sys 0).R.source e ν σ

noncomputable def centres (b : Basis τ ℝ Z) (c : τ) :=
  (M.sys (b.coord c)).R.central e ν σ

theorem same (l : Dual ℝ Z) (p : Dual ℝ U) :
    M.source ν σ p = (M.sys l).R.source e ν σ p := by
  refine paired_congr (hF := sample_cont σ ((M.sys 0).R.regular p).continuous)
    (hU := sample_cont σ ((M.sys l).R.regular p).continuous) fun n g => ?_
  change (M.sys 0).R.row p (σ.act n g) = (M.sys l).R.row p (σ.act n g)
  rw [(M.sys 0).rows,(M.sys l).rows]

theorem observe_row (l : Dual ℝ Z) (p : Dual ℝ U) (s : ℝ) :
    atHeight s (M.source ν σ p) =
      observe ν σ e s ((M.sys l).R.first.map p) := by
  rw [M.same ν σ l p]
  rfl

theorem observe_centre (b : Basis τ ℝ Z) (c : τ) (s : ℝ) :
    atHeight s (M.centres ν σ b c) = observe ν σ e s (M.sys (b.coord c)).R.third := rfl

end Measured

end QINilpotent.PaperI.Powers
