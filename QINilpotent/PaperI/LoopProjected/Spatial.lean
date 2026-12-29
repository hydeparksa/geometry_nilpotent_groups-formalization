module

public import QINilpotent.PaperI.LoopProjected.Error

/-! The spatial derivative of the relative potential has the desired high estimate. -/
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
variable (hd : d ∈ Icc (0:ℝ) 1) (hu : 1 + d < u) {y : Dual ℝ U}
    {τ : U →ₗ[ℝ] Dual ℝ U} (terms : SplitLinear μ T A y τ)

include B I h law H hν t terms hd hu

set_option maxHeartbeats 600000 in
theorem relative_space (hx : A.i ∈ T.first) (zero : ∀ g, R.k A.i g =ᵐ[μ] 0) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law (w true)
        (observe ν σ e u R.third - observe ν σ e u (π.project R).third)) := by
  have he := relative_error π f t law hν B I h H hd hu terms
  have J : Letter e σ (action S P) (w true) 1 :=
    ⟨(π.project R).P,(π.project R).strong,I.nonneg,I.eigen⟩
  have hm : Paid e ν σ μ (u-1)
      (fun g ω => R.main A.i g ω - (π.project R).main A.i g ω) := by
    have hu' : d < u-1 := by linarith
    have hb := paid_quadratic B.measured _ (fee_passive f hd.1 hx) hu' (e := e) (ν := ν)
    have hc := paid_quadratic B.restricted _ (fee_passive f hd.1 hx) hu' (e := e) (ν := ν)
    refine paid_congr ((hb.sub hc).mul (1/2)) ?_
    intro g
    filter_upwards [zero g,zero (P g)] with ω a b
    change (π.project R).k A.i g ω = 0 at b
    simp only [Potential.main,a,b,Pi.zero_apply]
    ring
  rw [map_sub,first_observation ν σ law I h,first_observation ν σ law J (π.space_eq h),
    add_sub_add_comm]
  exact (paid_sub (R.main_varies A.i) ((π.project R).main_varies A.i) hm).add
    (squareCosts μ) (paid_sub h.error (π.space_eq h).error he)

end QINilpotent.PaperI.Loops
