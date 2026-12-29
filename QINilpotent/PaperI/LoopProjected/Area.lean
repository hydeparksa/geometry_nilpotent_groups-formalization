module

public import QINilpotent.PaperI.LoopProjection.Physical

/-! When the changed slot is a velocity, transfer its derivative to the other slot and the test. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {w : Bool → L} {P : G →* G} (π : Projection e w P)
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
    {A : Coefficients Ω U} {R : Potential S T}
variable {σ : DyadicLaw G} {d : ℝ} {ι : Type*} [Fintype ι] (f : Flag.Frame T ι)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {u : ℝ} (B : Comparison π f σ d R)
    (I : Letter e σ S (w true) 1) (h : Equations R e (w true) A)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)

include B I h law H hν
omit [IsInvInvariant ν] in
set_option maxHeartbeats 600000 in
theorem relative_area (hu : 1 + d < u) (τ : U →ₗ[ℝ] Dual ℝ U) :
    Paid e ν σ μ (u-1) (fun g ω =>
      τ (R.f g ω) (A.v (R.P.shift g ω)) -
      τ ((π.project R).f g ω) (A.v ((π.project R).P.shift g ω))) := by
  let Q := π.project R
  have j := π.space_eq h
  have v := R.first.sub Q.first
  have dv : Differentiates μ e (w true) (fun g ω => R.f g ω - Q.f g ω)
      (fun g ω => A.v (R.P.shift g ω) - A.v (Q.P.shift g ω)) := by
    intro l g
    simp only [map_sub]
    exact rate_sub (h.df l g) (j.df l g)
  have D := j.diff.bilinear dv τ
  have hv := Q.first.bilinear v τ
  have hd := (j.vary.bilinear v τ).add (Q.first.bilinear (h.vary.sub j.vary) τ)
  have hh := ((B.projected.bilinear B.difference τ).high ν (ν.map e.exp.symm) hv hu
    (e := e)).derivative (squareCosts μ) H (w true)
  rw [observe_derivative ν σ law I hv hd D.scalar] at hh
  have y := paid_boxes (e := e) (ν := ν) (v.bilinear h.vary τ)
    (B.difference.bilinear h.speed_cost τ) (show d+0 < u-1 by linarith)
  have z := paid_boxes (e := e) (ν := ν) (j.vary.bilinear v τ)
    (j.speed_cost.bilinear B.difference τ) (show 0+d < u-1 by linarith)
  refine ((y.sub z).add (.of_varies hd hh)).congr ?_
  intro g ω
  simp only [Q,map_sub,LinearMap.sub_apply]
  ring

end QINilpotent.PaperI.Loops
