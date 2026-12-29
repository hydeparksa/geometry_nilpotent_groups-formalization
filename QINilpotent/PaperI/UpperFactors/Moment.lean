module

public import QINilpotent.PaperI.UpperMixed.Theorem
public import QINilpotent.PaperI.TraceGrowth.Anchor

/-! The box bound on the anchored potential gives finite moments on every test, including tests without cancellation. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Family e μ} {x : Hilbert μ} {s d : ℝ}

def Moments (f : Family e μ) := ∀ n φ, All (f n φ)

theorem Moments.height (h : Moments f) (s : ℝ) : Moments (atHeight s f) :=
  fun n φ => (h n φ).smul _

theorem Moments.sub (h : Moments f) (k : Moments g) : Moments (f-g) :=
  fun n φ => (h n φ).sub (k n φ)

theorem Moments.derivative [IsTopologicalGroup G] (h : Moments f) (law : smoothLaw e) (X : L) :
    Moments (Estimates.D law X f) := by
  intro n φ
  rw [D_apply,← neg_one_smul ℝ]
  exact (h n _).smul _

theorem moments_of_cost [IsProbabilityMeasure μ] [MeasurableSpace L]
    (ν : Measure L) (h : WeakCost d f) : Moments f := by
  let r := d + 1
  have t := h.strict ν (show d < r by unfold r; linarith)
  intro n φ
  have a : All (atHeight r f n φ) := (tested_at t (Cancels.trivial ν φ)).all n
  have b := a.smul ((2^n:ℝ)^r)
  rwa [atHeight_apply,smul_inv_smul₀ (by positivity : (2^n:ℝ)^r ≠ 0)] at b

end QINilpotent.PaperI.Upper
