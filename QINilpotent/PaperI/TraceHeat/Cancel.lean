module

public import QINilpotent.PaperI.TraceHeat.Equation

/-! The diagonal trace cancels the reading on the time arm. The sign of the clock is fixed by the sign in the marked equation. -/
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
variable {κ : Type*} [Fintype κ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [MeasurableSpace L]
    {w : Option κ → L} {m : κ → U}


variable {law : smoothLaw e} (h : Equation law ν σ w R m l s)

include h
theorem Equation.cancel (he : l = ∑ j, (T.T (m j)).flip (m j)) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law (w none) (observe ν σ e (2+s) R.third) +
        ∑ j, Estimates.D law (w (some j)) (Estimates.D law (w (some j))
          (observe ν σ e (2+s) R.third))) := by
  have hh := h.temporal.add (squareCosts μ)
    (High.sum (squareCosts μ) Finset.univ (fun j _ => h.spatial j j))
  rw [Finset.sum_add_distrib,← R.at_source,he,_root_.map_sum,atHeight_sum] at hh
  simp_rw [R.at_source] at hh
  have hi (a b c : Family e μ) : a - b + (c+b) = a + c := by abel
  rwa [hi] at hh

end QINilpotent.PaperI.Traces
