module

public import QINilpotent.PaperI.TracePairs.Integral

/-! The mixed equation at zero height. The ordered area is now paid by replacement, and the remaining stationary term needs only cancellation of mass. -/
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

variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {D q : ℝ} (t₀ : Shrinks σ e D q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable [FiniteDimensional ℝ U] (I : Letter e σ S Z 1) (h : Equations R e Z A)
    (J : Letter e σ S Z' 1) (h' : Equations R e Z' A')
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)

include I h J h' t₀ law hν H
theorem mixed_zero (he : Paid e ν σ μ 1 (R.error A))
    (pair : ordered T A.i ∈ integrals e σ R Z' 1 1) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law Z' (Estimates.D law Z (observe ν σ e 2 R.third)) +
        observe ν σ e 0 (R.first.map ((T.T A.i).flip A'.i))) := by
  have hi := paid_integral t₀ law hν J h' zero_lt_one le_rfl pair
  rw [sub_self] at hi
  have hl := R.shift_paid t₀ law hν (h'.lower A.i) (le_refl 0)
  have hh : Paid e ν σ μ 0
      (fun g ω => R.interior A' A.i g ω + (T.T A.i).flip A'.i (R.f g ω)) := by
    refine (hi.sub hl).congr ?_
    intro g ω
    simp only [Potential.interior,ordered_apply,LinearMap.flip_apply]
    ring
  rw [hessian ν σ law I J h h',show (2:ℝ)-1 = 1 by norm_num,sub_self,add_right_comm]
  exact (paid_add (h'.interior A.i) (R.first.map _) hh).add (squareCosts μ)
    ((he.observe_high _).derivative (squareCosts μ) H Z')

end QINilpotent.PaperI.Traces
