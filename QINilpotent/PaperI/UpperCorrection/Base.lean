module

public import QINilpotent.PaperI.UpperPreliminary.Theorem

/-! The effect on a based integral of subtracting a linear combination of rows with invariant coefficients. -/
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
    [IsTopologicalGroup G]

theorem change_additive {f : G → Hilbert μ} (hc : Continuous f)
    (ha : ∀ g y, f (g*y) = f g + S.T g (f y)) (g : G) (t : ℝ) :
    changeBase e S Y f g t = t • f g := by
  have he : Areas.along e Y f g = fun u => f g + S.T g (Areas.along e Y f 1 u) := by
    funext u
    rw [Areas.along,ha,Areas.along,one_mul]
  have hi := line_cont e Y hc 1
  erw [changeBase,he,Areas.based,Areas.total,Areas.total,
    intervalIntegral.integral_add intervalIntegrable_const
      (((S.T g).continuous.comp hi).intervalIntegrable _ _),
    (S.T g).intervalIntegral_comp_comm (hi.intervalIntegrable _ _),
    add_sub_cancel_right,intervalIntegral.integral_const,sub_zero]

theorem change_sub {f k : G → Hilbert μ} (hf : Continuous f) (hk : Continuous k)
    (g : G) (t : ℝ) :
    changeBase e S Y (fun y => f y - k y) g t =
      changeBase e S Y f g t - changeBase e S Y k g t := by
  have he (z) : Areas.total (Areas.along e Y (fun y => f y - k y) z) t =
      Areas.total (Areas.along e Y f z) t - Areas.total (Areas.along e Y k z) t :=
    intervalIntegral.integral_sub ((line_cont e Y hf z).intervalIntegrable _ _)
      ((line_cont e Y hk z).intervalIntegrable _ _)
  simp only [changeBase,Areas.based,he,map_sub]
  abel

end QINilpotent.PaperI.Upper
