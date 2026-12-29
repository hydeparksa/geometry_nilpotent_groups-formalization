module

public import QINilpotent.PaperI.LoopList.Free
public import QINilpotent.PaperI.PowerCosts.Area
public import QINilpotent.PaperI.PowerCosts.Sums

/-! Moving between almost-everywhere formulae and high tests for linear combinations. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
    {d d' : ℝ} {F K : G → Ω → ℝ}

theorem paid_congr (h : Paid e ν σ μ d F) (he : ∀ g, F g =ᵐ[μ] K g) :
    Paid e ν σ μ d K := by
  obtain ⟨A,hc,hA,hh⟩ := h
  exact ⟨A,hc,fun n g => (hA n g).trans (he _),hh⟩

variable [IsProbabilityMeasure μ]

theorem paid_add (v : Varies μ F) (w : Varies μ K)
    (h : Paid e ν σ μ d (fun g ω => F g ω + K g ω)) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e d v + observe ν σ e d w) := by
  rw [← observe_add ν σ e _ v w (v.add w) (fun _ => ae_eq_refl _)]
  exact h.observe_high _

omit [MeasurableSpace L] in
theorem observe_sub (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (σ : DyadicLaw G)
    (e : ExpChart G L) (d : ℝ) (v : Varies μ F) (w : Varies μ K) :
    observe ν σ e d (v.sub w) = observe ν σ e d v - observe ν σ e d w := by
  apply eq_sub_iff_add_eq.mpr
  exact (observe_add ν σ e d (v.sub w) w v
    (fun _ => Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)).symm

theorem paid_sub (v : Varies μ F) (w : Varies μ K)
    (h : Paid e ν σ μ d (fun g ω => F g ω - K g ω)) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e d v - observe ν σ e d w) := by
  rw [← observe_sub]
  exact h.observe_high _

theorem paid_boxes (v : Varies μ F) (h : Boxes μ σ d F) (hd : d < d') :
    Paid e ν σ μ d' F := .of_varies v (h.high ν _ v hd)

end QINilpotent.PaperI.Loops
