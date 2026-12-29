module

public import QINilpotent.PaperI.LoopEquations.Error
public import QINilpotent.PaperI.LoopSecond.High

/-! Reading a second marking on a time letter. Taking one more derivative removes the incoming row. -/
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
variable {ι : Type*} [Fintype ι] {c : Coordinates T ι}
    (area : Paid e ν σ μ (d-a) (fun g ω => τ (R.f g ω) (A.v (R.P.shift g ω))))
    (inc : Paid e ν σ μ (d-a) (density c R A))

variable (hi : A.i = 0) (zero : ∀ g, size 2 ((R.second 0).field g) = 0) (hd : a ≤ d)

include I h j t law hν area inc hi zero hd

theorem time_equation :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e d R.third) - observe ν σ e (d-a) (R.first.map y)) := by
  have he : Paid e ν σ μ (d-a) (fun g ω => R.error A g ω - y (R.f g ω)) := by
    have hh := error_remainder h j t law hν area inc (sub_nonneg.mpr hd)
    rwa [hi,map_zero,zero_add] at hh
  have hm : Paid e ν σ μ (d-a) (R.main A.i) := by
    refine paid_congr .zero (fun g => ?_)
    have hz : (R.second 0).field g = 0 := norm_eq_zero.mp ((size_two _).symm.trans (zero g))
    have hh := (R.second 0).ae g
    rw [hz] at hh
    filter_upwards [hh.symm.trans (Lp.coeFn_zero _ _ _)] with ω hw
    simp [Potential.main,hi,hw]
  rw [first_observation ν σ law I h,add_sub_assoc]
  exact (hm.observe_high _).add (squareCosts μ) (paid_sub h.error (R.first.map y) he)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)

include H in
theorem time_square (ray : RayPower e (fun g p => size p (R.row y g)) X s)
    (hs : a*s < d-a) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (Estimates.D law X (observe ν σ e d R.third))) := by
  have hh := (time_equation I h j t law hν area inc hi zero hd).derivative (squareCosts μ) H X
  rw [map_sub] at hh
  have hy : High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e (d-a) (R.first.map y))) :=
    ray_derivative ν _ law I (R.regular _) (R.row_add _) ray hs
  simpa only [sub_add_cancel] using hh.add (squareCosts μ) hy

end QINilpotent.PaperI.Loops
