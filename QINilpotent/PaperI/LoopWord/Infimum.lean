module

public import QINilpotent.PaperI.LoopWord.Bracket

/-! The optimal division of the two weights remains valid at unattained endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {X Y : L} {N : Submodule ℝ L} {J : Subgroup G} {w : G → ℝ≥0∞ → ℝ} {a s t δ : ℝ}
    {n : ℕ} (C : CentralFiltration e n) (m : e.matches J N) (len : Length J w)

include C m len

theorem mixed_ray (hX : X ∈ N) (hY : Y ∈ N)
    (ht : 0 ≤ t) (hs : 0 < s) (hx : ∀ a, t < a → RayPower e w X a)
    (hy : ∀ b, s < b → RayPower e w Y b) :
    threshold (RayPower e w (e.ad X Y)) ≤ t*s/(t+s) := by
  let δ := s/(t+s)
  have hp : 0 < t+s := by linarith
  have hd : δ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.le hp.le,(div_le_one hp).mpr (by linarith)⟩
  have hi : δ*t = t*s/(t+s) := by unfold δ; ring
  have hj : (1-δ)*s = t*s/(t+s) := by unfold δ; field_simp; ring
  refine Height.bound (by positivity) ?_
  intro a ha
  let ε := a-t*s/(t+s)
  have he : 0 < ε := sub_pos.mpr ha
  apply unbalanced C m len hX hY hd (hx (t+ε) (by linarith)) (hy (s+ε) (by linarith))
  · rw [mul_add,hi]
    have := mul_le_of_le_one_left he.le hd.2
    unfold ε at *
    linarith
  rw [mul_add,hj]
  have := mul_le_of_le_one_left he.le (show 1-δ ≤ 1 by linarith [hd.1])
  unfold ε at *
  linarith

omit C m len in
theorem combine_loop {α w : ℝ} (ha : α ∈ Ioc (1:ℝ) 2)
    (ht : 0 ≤ t) (hs : s ∈ Icc (0:ℝ) (1/3))
    (loop : s ≤ (2-α*s)*w) (word : 0 < s → w ≤ t*s/(t+s)) :
    s ≤ t/(1+α*t) := by
  have hα : 0 < α := by linarith [ha.1]
  rcases hs.1.eq_or_lt with he | hp
  · rw [← he]; positivity
  have pos : 0 < t+s := by linarith
  have hq : 0 ≤ 2-α*s := by linarith [room ha hs]
  have hh := loop.trans (mul_le_mul_of_nonneg_left (word hp) hq)
  rw [← mul_div_assoc,le_div_iff₀ pos] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  nlinarith

end QINilpotent.PaperI.Loops
