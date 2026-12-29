module

public import QINilpotent.PaperI.LoopWeighted.Box

/-! Crude box estimates supply the unit intervals in the bisection and replacement arguments. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {a d u : ℝ} {p q : ι → ℝ} {c : Coordinates T ι}
    {B : Set G}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

theorem boxes_sum {g : ι → G → Ω → ℝ} (hd : 0 ≤ d)
    (h : ∀ i, Boxes μ σ d (g i)) : Boxes μ σ d (fun x ω => ∑ i, g i x ω) := by
  classical
  have hh (s : Finset ι) : Boxes μ σ d (fun x ω => ∑ i ∈ s, g i x ω) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact (Boxes.fixed 0).raise hd
    | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
  exact hh _

variable (h : Equations R e X A) (hf : Boxes μ σ d R.f) (hd : 0 ≤ d)
include hf hd

theorem unmarked_box (x : U) :
    BoxCost d (sample σ (unmarked_varies h x).field) := by
  have hh := (Boxes.fixed x).triple hf (h.speed_cost.scale (1/2)) T
  rw [zero_add,add_zero] at hh
  exact (((Boxes.real R.P (h.lower x)).raise hd).add hh).cost (unmarked_varies h x)

theorem density_box (c : Coordinates T ι) :
    BoxCost (d+d) (sample σ (E c h)) := by
  have hl (i : ι) : Boxes μ σ d
      (fun x ω => c.r i (R.f x ω) * A.lower (c.e i) (R.P.shift x ω)) := by
    have hh := (hf.map (c.r i)).bilinear (Boxes.real R.P (h.lower (c.e i)))
      (LinearMap.mul ℝ ℝ)
    rw [add_zero] at hh
    exact hh
  have ht := (hf.triple hf h.speed_cost T).div 3
  rw [add_zero] at ht
  exact (((boxes_sum hd hl).raise (le_add_of_nonneg_right hd)).add ht).cost (density_varies c h)

end QINilpotent.PaperI.Loops
