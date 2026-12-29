module

public import QINilpotent.PaperI.LoopSecond.Origin
public import QINilpotent.PaperI.LoopRows.Integrals

/-! First derivative of a second increment and the identification of the unmarked integral when the first marking vanishes. -/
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

variable (h : Equations R e X A) (x : U)

theorem second_rate (g : G) :
    HasDerivAt (fun t : ℝ => (R.second x).field (g * e.exp (t • X)))
      ((unmarked_varies h x).field g + R.row ((T.T x).flip A.i) g) 0 := by
  refine (h.dk x g).origin (fun _ => (R.second x).ae _) ?_
  filter_upwards [Lp.coeFn_add ((unmarked_varies h x).field g) (R.row ((T.T x).flip A.i) g),
    (unmarked_varies h x).ae g,R.row_ae ((T.T x).flip A.i) g] with ω ho hp hq
  rw [ho,Pi.add_apply,hp,hq]
  simp only [unmarked,Potential.kVelocity,LinearMap.flip_apply,map_add]
  ring

theorem second_total [IsTopologicalGroup G] (t : ℝ) :
    (R.second x).field (e.exp (t • X)) =
      K₀ h x t + Areas.based e X (R.row ((T.T x).flip A.i)) t := by
  have r := regular_line (unmarked_varies h x).regular e X 1
  have v := regular_line (R.regular ((T.T x).flip A.i)) e X 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => line_derivative (second_rate h x) 1 s)
    ((r.add v).continuous.intervalIntegrable _ _)
  rw [K₀,Areas.based,Areas.based,← r.total_add v]
  simpa only [Areas.total,Areas.along,zero_smul,e.zero,one_mul,second_one,sub_zero] using! he.symm

theorem zero_mark [IsTopologicalGroup G] (hi : A.i = 0) (t : ℝ) :
    K₀ h x t = (R.second x).field (e.exp (t • X)) := by
  rw [second_total h x,hi,map_zero]
  have h0 (g : G) : R.row 0 g = 0 := by
    apply Lp.ext
    refine (R.row_ae 0 g).trans ?_
    exact (Lp.coeFn_zero _ _ _).symm
  simp only [Areas.based,Areas.total,Areas.along,h0,intervalIntegral.integral_zero,add_zero]

end QINilpotent.PaperI.Loops
