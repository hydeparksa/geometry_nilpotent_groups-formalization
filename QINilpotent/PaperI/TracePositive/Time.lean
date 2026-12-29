module

public import QINilpotent.PaperI.TracePositive.Margin

/-! On the derived arm the deficit in a first weight pays for the excess in the corresponding second increment. The total cost is strictly below two plus the desired height. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

namespace Plan
variable (A : Plan E B κ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option κ) ℝ V)
    (tr : E.Run F v A.list) {σ : DyadicLaw F.G}
    (b : Letters σ F.e (fun j => F.i (v j)) weights)

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (hs : E.time A.Z < s)

include b hs

set_option maxHeartbeats 600000 in
theorem time_line :
    ∃ q < 2+s, LineCost F.e (F.i (v none)) (q-2)
      (sample σ (Loops.E (Coordinates.frame f) (tr.equations none))) := by
  obtain ⟨w,hw,hw'⟩ := exists_between hs
  obtain ⟨q,hq,hq'⟩ := exists_between (show 2+w < 2+s by linarith)
  have hn := E.time_nonneg A.Z
  let h := tr.equations none
  have I : Letter F.e σ _ (F.i (v none)) 2 := b.letter tr.R.strong tr.R.P none
  have he (j) : ArmCost ((q - fee f 1 j)/2) (K₀ h ((Coordinates.frame f).e j)) := by
    have hz : (tr.B none).i = 0 := (tr.marks _).trans (E.zero _ A.derived)
    rw [show K₀ h ((Coordinates.frame f).e j) =
      fun t : ℝ => (tr.R.second (f.e j)).field (F.e.exp (t • F.i (v none))) from
      funext (zero_mark h _ hz)]
    exact ray_arm (tr.R.second (f.e j)).regular (E.run_kappa F v A.list tr
      (j := none) A.derived hw j _ (by rw [fee_one]; linarith))
  have inc := incoming_cost h I (A.measured F v tr b)
    (fun l n p hp => (fee_total f zero_le_one l n p hp).trans (show 2*1 ≤ q by linarith))
    he (fun j => by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel])
  exact ⟨q,hq',inc.line I (density_varies _ h).continuous
    (density_box h (A.raw F v tr b) zero_le_one _) (by norm_num) (by linarith)⟩

end Plan

end QINilpotent.PaperI.Traces
