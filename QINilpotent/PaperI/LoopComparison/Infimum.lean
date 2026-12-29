module

public import QINilpotent.PaperI.LoopComparison.Choice
public import QINilpotent.PaperI.LoopInfimum.Regular

/-! Taking the infimum of the time costs avoids any assumption that either endpoint is attained. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

theorem loop_infimum {P W : ℝ → Prop} {α : ℝ} (ha : α ∈ Ioc (1:ℝ) 2)
    (hs : P (1/3)) (hw : W (1/2))
    (h : ∀ w ∈ Icc (0:ℝ) (1/2), W w → ∀ b u : ℝ, Schedule b (drop α b) u w → P u) :
    threshold P ≤ (2-α*threshold P) * threshold W := by
  let s := threshold P
  have hi : s ∈ Icc (0:ℝ) (1/3) :=
    ⟨le_csInf (show {r | 0 ≤ r ∧ P r}.Nonempty from ⟨_,by norm_num,hs⟩) fun _ hx => hx.1,
      Height.le (by norm_num) hs⟩
  have hq : 0 < 2-α*s := by linarith [room ha hi]
  apply (div_le_iff₀' hq).mp
  refine le_csInf (show {r | 0 ≤ r ∧ W r}.Nonempty from ⟨_,by norm_num,hw⟩) ?_
  rintro w ⟨hw₀,hw'⟩
  apply (div_le_iff₀' hq).mpr
  by_contra! hlt
  have hw₁ : w ≤ 1/2 := by nlinarith [room ha hi,hi.2,hw₀]
  obtain ⟨b,u,z,hu⟩ := choose_schedule ha hi hw₀ hlt
  exact (not_le_of_gt hu) (Height.le z.positive_u.le (h w ⟨hw₀,hw₁⟩ hw' b u z))

end QINilpotent.PaperI.Loops
