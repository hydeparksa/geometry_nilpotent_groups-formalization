module

public import QINilpotent.PaperI.LoopRows.Integrals

/-! Paper I §§9–10, the integrated change-of-base identity (Einc) with arbitrary markings. The unmarked second increment is on the right interval. -/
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
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (b : Coordinates T ι) (h : Equations R e X A)

variable [IsTopologicalGroup G]

theorem einc (g : G) (t : ℝ) :
    changeBase e S X (E b h) g t =
      (endpoint_varies R g).field (g * e.exp (t • X)) +
        ∑ i, product (R.row (b.r i) g) (S.T g (K₀ h (b.e i) t)) := by
  let V := (rate_varies h g).field
  let p (i : ι) (s : ℝ) := lowerProduct b h g (e.exp (s • X)) i
  have he (s : ℝ) : Areas.along e X (E b h) g s - S.T g (Areas.along e X (E b h) 1 s) =
      Areas.along e X V g s + ∑ i, p i s := by
    simp only [Areas.along,one_mul]
    exact density_difference b h g _
  have re : Areas.Regular (E b h) := (density_varies b h).regular
  have r₁ := regular_line re e X 1
  have r₂ := regular_line re e X g
  have rp (i : ι) : Continuous (p i) := (lower_regular b h g i).continuous
  have rv : Continuous (Areas.along e X V g) := line_cont e X (rate_varies h g).continuous g
  have rp' : Continuous (fun s => ∑ i, p i s) := continuous_finsetSum _ (fun i _ => rp i)
  rw [changeBase,Areas.based,← r₁.total_spatial,← endpoint_total h g]
  unfold Areas.total
  rw [← intervalIntegral.integral_sub (r₂.continuous.intervalIntegrable _ _)
    ((r₁.spatial R.P g).continuous.intervalIntegrable _ _),funext he,
    intervalIntegral.integral_add (rv.intervalIntegrable _ _) (rp'.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (rp i).intervalIntegrable _ _)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => lower_total b h g t i)

end QINilpotent.PaperI.Loops
