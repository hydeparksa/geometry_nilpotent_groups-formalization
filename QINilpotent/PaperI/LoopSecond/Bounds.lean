module

public import QINilpotent.PaperI.LoopSecond.High
public import QINilpotent.PaperI.AreaWeighted.Arms

/-! Old bounds for a single arm from the based second integral and the fresh marked coordinate. -/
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
variable {σ : DyadicLaw G} {a d u : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) (x : U)

variable [IsTopologicalGroup G] {b v : ℝ}

omit [FiniteDimensional ℝ U] [IsTopologicalGroup G] in
theorem first_based (l : Dual ℝ U)
    (ray : RayPower e (fun g t => size t (R.row l g)) X b) :
    ArmCost (1+b) (Areas.based e X (R.row l)) := by
  have hh := ray_arm (R.regular l) ray
  have hl : Areas.along e X (R.row l) 1 = fun t : ℝ => R.row l (e.exp (t • X)) := by
    funext t
    rw [Areas.along,one_mul]
  rw [Areas.based,hl]
  exact hh.total ((R.regular l).continuous.comp
    (e.exp.continuous.comp (continuous_id.smul continuous_const)))

include I in
theorem second_half (hk : ArmCost v (K₀ h x)) (hv : a*v ≤ d)
    (ray : RayPower e (fun g t => size t (R.row ((T.T x).flip A.i) g)) X b)
    (hb : a*(1+b) ≤ d) :
    CostOn (Icc (0:ℝ) 1) d (fun n t => sample σ (R.second x).field n (e.exp (t • X))) := by
  refine ((hk.half I.nonneg hv).add ((first_based _ ray).half I.nonneg hb)).congr ?_
  intro n t _
  rw [sample,I.dilation,second_total h]

include I in
theorem zero_half (hi : A.i = 0) (hk : ArmCost v (K₀ h x)) (hv : a*v ≤ d) :
    CostOn (Icc (0:ℝ) 1) d (fun n t => sample σ (R.second x).field n (e.exp (t • X))) := by
  refine (hk.half I.nonneg hv).congr ?_
  intro n t _
  rw [sample,I.dilation,zero_mark h x hi]

end QINilpotent.PaperI.Loops
