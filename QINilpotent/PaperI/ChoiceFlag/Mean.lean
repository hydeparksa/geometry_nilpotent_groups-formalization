module

public import QINilpotent.PaperI.ChoiceFlag.Natural

/-! Estimate the average on a fixed angular band by taking its derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
open Threshold Frequency Real
variable {r t : ℝ} (B : Band hS e M Y r) (A : Band hS e M Y t)

theorem derivative (hS : S.Strong) (Y : L) (x : E) (t : ℝ) :
    S.HasD e Y (inc e S Y x t) (S.T (e.exp (t • Y)) x - x) := by
  unfold Action.HasD inc
  simp_rw [← (S.T _).intervalIntegral_comp_comm
    ((line_cont hS e Y x).intervalIntegrable _ _),← S.mul,← e.line]
  simpa only [zero_smul,e.zero,S.one] using translate_deriv (line_cont hS e Y x) t

theorem mean_derivative (hS : S.Strong) (Y : L) (x : E) {t : ℝ} (ht : 0 < t) :
    ∃ z, S.HasD e Y (mean hS e Y t x) z ∧ ‖z‖ ≤ ‖x‖ / t := by
  refine ⟨_,((derivative (e := e) hS Y x t).sub
    (derivative (e := e) hS Y x (-t))).smul (2*t)⁻¹,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),
    sub_sub_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  rw [S.norm,S.norm]
  exact le_of_eq (by field_simp; ring)

include B in
theorem decay (hr : 0 < r) (ht : 0 < t) (hx : x ∈ B.piece.W) :
    ‖mean hS e Y t x‖ ≤ factor * r * (‖x‖ / t) := by
  obtain ⟨z,d,h⟩ := mean_derivative (e := e) hS Y x ht
  have hm : mean hS e Y t x ∈ B.piece.W := by
    have hh := B.piece.mem (mean hS e Y t x)
    rwa [← mean_comm,B.piece.eq hx] at hh
  exact (B.inverse hr hm d).trans (mul_le_mul_of_nonneg_left h (mul_pos factor_pos hr).le)

end QINilpotent.PaperI.Choices
