module

public import QINilpotent.PaperI.LoopComparison.Physical
public import QINilpotent.PaperI.LoopInfimum.Basic

/-! Choose the time weight and the target exponent strictly inside the available margins. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
noncomputable def drop (α b : ℝ) := b-1+(2-b)/α

noncomputable def ratio (n : ℕ) := ((n:ℝ)+2)/(n+1)

theorem ratio_bounds (n : ℕ) : ratio n ∈ Ioc (1:ℝ) 2 := by
  unfold ratio
  rw [mem_Ioc,lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem drop_ratio (n : ℕ) (b : ℝ) : drop (ratio n) b = 1 - (2-b)/((n:ℝ)+2) := by
  unfold drop ratio
  field_simp
  ring

theorem drop_two (b : ℝ) : drop 2 b = b/2 := by unfold drop; ring

variable {α s w : ℝ} (ha : α ∈ Ioc (1:ℝ) 2) (hs : s ∈ Icc (0:ℝ) (1/3))
include ha hs

theorem room : 4/3 ≤ 2-α*s := by nlinarith [ha.2,hs.1,hs.2]

theorem choose_schedule (hw : 0 ≤ w) (bad : (2-α*s)*w < s) :
    ∃ b u : ℝ, Schedule b (drop α b) u w ∧ u < s := by
  have ha' : 0 < α := by linarith [ha.1]
  have hs' : 0 < s := lt_of_le_of_lt (mul_nonneg (by linarith [room ha hs]) hw) bad
  have h : ∀ᶠ b : ℝ in 𝓝[>] (2-α*s), b*w < s :=
    (continuousWithinAt_id.mul continuousWithinAt_const).eventually (gt_mem_nhds bad)
  have ht : 2-α*s < 2 := sub_lt_self _ (mul_pos ha' hs')
  have h₁ : ∀ᶠ b : ℝ in 𝓝[>] (2-α*s), 2-α*s < b := self_mem_nhdsWithin
  have h₂ : ∀ᶠ b : ℝ in 𝓝[>] (2-α*s), b < 2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  obtain ⟨b,hb,hb',hy⟩ := (h₁.and (h₂.and h)).exists
  have hl : (2-b)/α < s := (div_lt_iff₀ ha').mpr (by nlinarith)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hy hl)
  have hd : (2-b)/2 ≤ (2-b)/α := div_le_div_of_nonneg_left (by linarith) ha' ha.2
  have hd' : (2-b)/α ≤ 2-b := div_le_self (by linarith) ha.1.le
  refine ⟨b,u,⟨(room ha hs).trans_lt hb,hb',?_,?_,hw,(le_max_left _ _).trans_lt hu,?_,
    by linarith [hs.2]⟩,hu'⟩ <;> unfold drop <;> linarith [(le_max_right _ _).trans_lt hu]

end QINilpotent.PaperI.Loops
