module

public import QINilpotent.PaperI.LoopEquations.Pair
public import QINilpotent.PaperI.PowerCosts.Shift

/-! Only the fixed shift, an ordered area, a deterministic row and the integrated density occur in the error. -/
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
    (area : Paid e ν σ μ d (fun g ω => τ (R.f g ω) (A.v (R.P.shift g ω))))
    (inc : Paid e ν σ μ d (density c R A))

include h j t law hν area inc

omit [FiniteDimensional ℝ U] [IsMulRightInvariant ν] [SFinite ν] in
theorem error_remainder (hd : 0 ≤ d) :
    Paid e ν σ μ d (fun g ω => R.error A g ω - (τ.flip A.i + y) (R.f g ω)) := by
  have hc := R.shift_paid t law hν h.fixed hd
  refine paid_congr ((hc.add (area.mul (1/2))).add inc) ?_
  intro g
  filter_upwards [(R.P.mp g).quasiMeasurePreserving.ae (j.expand c)] with ω he
  simp only [Potential.error,density,LinearMap.add_apply,LinearMap.flip_apply,he]
  ring

omit [FiniteDimensional ℝ U] [IsMulRightInvariant ν] [SFinite ν] in
theorem spatial_error (hf : Boxes μ σ u R.f) (hu : 0 ≤ u) (hd : u < d) :
    Paid e ν σ μ d (R.error A) := by
  let l := τ.flip A.i + y
  have hp := paid_boxes (ν := ν) (e := e) (R.first.map l) (hf.map l) hd
  refine ((error_remainder h j t law hν area inc (hu.trans hd.le)).add hp).congr ?_
  intro g ω
  exact sub_add_cancel _ _

end QINilpotent.PaperI.Loops
