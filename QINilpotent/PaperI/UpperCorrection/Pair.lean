module

public import QINilpotent.PaperI.UpperCorrection.Linear

/-! The coefficients can be pulled through every weak pairing. The high estimate therefore uses exactly the combination occurring in the drift equation. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Loops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A : Diagonal T ι}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U} {β : ι → Hilbert μ} {s : ℝ}
    [IsProbabilityMeasure μ]
variable (D : Slopes R A e Y s β)
include D
variable {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsFiniteMeasureOnCompacts ν] {d : ℝ}

theorem Slopes.pair (m : ∀ j, Moments (R.source e ν σ (A.x j))) :
    atHeight d (paired (e := e) ν (sample σ (adjustment R A β))
      (sample_cont σ D.regular.continuous)) =
      combine D.poly (fun j => (m j).height d) := by
  let V (j : ι) (n : ℕ) (g : G) := product (β j) (sample σ (R.row (A.x j)) n g)
  have h (j : ι) (n : ℕ) : Areas.Regular (sample σ (R.row (A.x j)) n) :=
    (R.regular _).comp (σ.cont (n:ℤ))
  have hv (j n) : Continuous (V j n) :=
    ((Areas.Regular.fixed (D.poly j).all).product (h j n)).continuous
  refine Eq.trans (congrArg (atHeight d) (paired_sum (e := e) (ν := ν) (V := V) Finset.univ hv)) ?_
  rw [atHeight_sum,combine]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (factor_height (x := β j) (D.poly j).all (m j) d).symm
  apply congrArg (atHeight d)
  funext n
  exact LinearMap.ext fun φ => ((h j n).product_pair ν (β j) (D.poly j).all φ).symm

end QINilpotent.PaperI.Upper
