module

public import QINilpotent.PaperI.TraceEquations.Brace

/-! The ordered Hessian equation and a pure cube estimate. The last derivative of the cube uses only a fresh power. -/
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
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)

include m hf I h terms ha ha' hd t₀ law hν H

theorem mixed_high (J : Letter e σ S Z' b) (h' : Equations R e Z' A')
    (hb : 0 < b) (hb' : b ≤ 1) (pair : ordered T A.i ∈ integrals e σ R Z' b (d-a)) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law Z' (Estimates.D law Z (observe ν σ e d R.third)) +
        observe ν σ e (d-a-b) (R.first.map ((T.T A.i).flip A'.i))) := by
  have he := error_high m t₀ law hν hf I h terms ha ha' hd
  have hi := paid_integral t₀ law hν J h' hb (by linarith : b ≤ d-a) pair
  have hl := R.shift_paid t₀ law hν (h'.lower A.i) (by linarith : 0 ≤ d-a-b)
  have hh : Paid e ν σ μ (d-a-b)
      (fun g ω => R.interior A' A.i g ω + (T.T A.i).flip A'.i (R.f g ω)) := by
    refine (hi.sub hl).congr ?_
    intro g ω
    simp only [Potential.interior,ordered_apply,LinearMap.flip_apply]
    ring
  rw [hessian ν σ law I J h h',add_right_comm]
  exact (paid_add (h'.interior A.i) (R.first.map _) hh).add (squareCosts μ)
    ((he.observe_high _).derivative (squareCosts μ) H Z')

theorem cube_high (pair : ordered T A.i ∈ integrals e σ R Z a (d-a))
    (ray : RayPower e (fun g p => size p (R.row ((T.T A.i).flip A.i) g)) Z s)
    (hs : a*s < d-a-a) :
    High (Square μ) (ν.map e.exp.symm)
      ((Estimates.D law Z ^ 3) (observe ν σ e d R.third)) := by
  have hh := mixed_high m t₀ law hν hf I h terms ha ha' hd H I h ha ha' pair
  have he := hh.derivative (squareCosts μ) H Z
  rw [map_add] at he
  have hr : High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law Z (observe ν σ e (d-a-a) (R.first.map ((T.T A.i).flip A.i)))) :=
    ray_derivative ν _ law I (R.regular _) (R.row_add _) ray hs
  rw [pow_succ',pow_two,mul_apply_eq_comp,mul_apply_eq_comp]
  simpa only [add_sub_cancel_right] using he.sub (squareCosts μ) hr

end QINilpotent.PaperI.Traces
