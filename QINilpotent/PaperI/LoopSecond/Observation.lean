module

public import QINilpotent.PaperI.LoopSecond.Derivative
public import QINilpotent.PaperI.LoopUnmarked.Theorem

/-! On the normalised list a first derivative of the second increment reads the marked row plus the unmarked density. -/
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
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (ρ : Measure L) (law : smoothLaw e)

include law I in
omit [MeasurableSpace L] in
theorem second_observation (d : ℝ) :
    Estimates.D law X (observe ν σ e d (R.second x)) =
      observe ν σ e (d-a) (unmarked_varies h x) +
        observe ν σ e (d-a) (R.first.map ((T.T x).flip A.i)) := by
  let v := unmarked_varies h x
  let w := R.first.map ((T.T x).flip A.i)
  rw [← observe_add ν σ e _ v w (v.add w) (fun _ => ae_eq_refl _)]
  refine observe_derivative ν σ law I (R.second x) (v.add w) ?_ d
  intro g
  refine (h.dk x g).congr (fun _ => ae_eq_refl _) (ae_eq_refl _) ?_
  exact Eventually.of_forall fun _ => by
    simp only [Potential.kVelocity,unmarked,map_add,LinearMap.flip_apply]
    ring

include law I in
theorem second_reading
    (hk : High (Square μ) ρ (Estimates.D law X (observe ν σ e d (R.second x))))
    (hu : LineCost e X u (sample σ (unmarked_varies h x).field)) (hd : u < d-a) :
    High (Square μ) ρ (observe ν σ e (d-a) (R.first.map ((T.T x).flip A.i))) := by
  rw [second_observation I h x ν law] at hk
  have hw := (hu.strict ν law (sample_cont σ (unmarked_varies h x).continuous) hd ρ).high
  change High _ _ (observe ν σ e (d-a) (unmarked_varies h x)) at hw
  simpa only [add_sub_cancel_left] using hk.sub (squareCosts μ) hw

end QINilpotent.PaperI.Loops
