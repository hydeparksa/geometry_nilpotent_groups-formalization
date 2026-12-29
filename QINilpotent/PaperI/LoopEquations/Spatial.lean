module

public import QINilpotent.PaperI.LoopEquations.Error
public import QINilpotent.PaperI.LoopSecond.High

/-! Reading the second coordinate from the first marked equation, and controlling pure second derivatives of the third potential. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable {σ : DyadicLaw G} {a b d u v s : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
    (j : SplitLinear μ T A y τ)
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable (err : Paid e ν σ μ (d-a) (R.error A))
    (quad : Paid e ν σ μ (d-a) (fun g ω => T.T (R.f g ω) (R.f g ω) A.i))
include I h law err quad

omit [FiniteDimensional ℝ L] [BorelSpace L] [IsInvInvariant ν] in
theorem marked_equation :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e d R.third) + observe ν σ e (d-a) (R.second A.i)) := by
  have hh : Paid e ν σ μ (d-a) (fun g ω => R.main A.i g ω + R.k A.i g ω) :=
    (quad.mul (1/2)).congr (by intro g ω; simp only [Potential.main]; ring)
  rw [first_observation ν σ law I h,add_right_comm]
  exact (paid_add (R.main_varies A.i) (R.second A.i) hh).add (squareCosts μ) (err.observe_high _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)

include hν H in
omit [IsInvInvariant ν] in
theorem spatial_square
    (hk : High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e (d-a) (R.second A.i)))) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (Estimates.D law X (observe ν σ e d R.third))) := by
  have hh := (marked_equation I h law err quad).derivative (squareCosts μ) H X
  rw [map_add] at hh
  simpa only [add_sub_cancel_right] using hh.sub (squareCosts μ) hk

end QINilpotent.PaperI.Loops
