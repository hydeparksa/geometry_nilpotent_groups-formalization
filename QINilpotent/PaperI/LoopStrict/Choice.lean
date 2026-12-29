module

public import QINilpotent.PaperI.LoopInfimum.Regular

/-! A contradiction to the lower bound leaves room above the passive power and below the ordinary power. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

theorem choose_lower {t s : ℝ} (ht : t ≤ 1/2) (hs : 0 ≤ s) (bad : s < t/(2-t)) :
    ∃ a w u : ℝ, 3/2 ≤ a ∧ s < w ∧ 0 < u ∧ u < t ∧ 2 < a+u ∧ a*w < u := by
  have he : (2-t)*s < t := (lt_div_iff₀' (by linarith : 0 < 2-t)).mp bad
  have hm : ∀ᶠ a : ℝ in 𝓝[>] (2-t), a*s < t :=
    (continuousWithinAt_id.mul continuousWithinAt_const).eventually (gt_mem_nhds he)
  have hc : ∀ᶠ a : ℝ in 𝓝[>] (2-t), 2-t < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ha'⟩ := (hc.and hm).exists
  have hn : 0 < a := by linarith
  obtain ⟨w,hw,hw'⟩ := exists_between ((lt_div_iff₀' hn).mpr ha')
  have hv := (lt_div_iff₀' hn).mp hw'
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt (show 2-a < t by linarith) hv)
  have hy := (le_max_right _ _).trans_lt hu
  exact ⟨a,w,u,by linarith,hw,(mul_pos hn (hs.trans_lt hw)).trans hy,hu',
    by linarith [(le_max_left _ _).trans_lt hu],hy⟩

end QINilpotent.PaperI.Loops
