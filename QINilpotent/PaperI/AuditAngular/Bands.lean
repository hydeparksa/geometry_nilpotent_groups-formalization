module

public import QINilpotent.PaperI.AuditAngular.Extremal

/-! The scale attached to the inverse norm detects the exact angular threshold from either side. -/
@[expose] public section
namespace QINilpotent.PaperI.Angular
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

open Threshold Frequency Real
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L} {x y z : E}
    {p r s : ℝ}
variable [CompleteSpace E] {hS : S.Strong} {M V : Space S}

theorem sinc_strict {x : ℝ} (hx : 1 < x) : sinc x < sin 1 := by
  have pos := zero_lt_one.trans hx
  rw [sinc_of_ne_zero pos.ne']
  rcases le_total x π with hx' | hx'
  · have hh := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩ ⟨pos.le,hx'⟩
      pos.ne (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)) (inv_pos.mpr pos)
    simpa [inv_mul_cancel₀ pos.ne',div_eq_inv_mul] using hh
  have v := Real.mul_le_sin zero_le_one (by linarith [two_le_pi] : (1:ℝ) ≤ π/2)
  rw [mul_one] at v
  refine lt_of_lt_of_le ?_ v
  rw [div_lt_div_iff₀ pos pi_pos]
  linarith [mul_le_mul_of_nonneg_right (sin_le_one x) pi_pos.le,pi_pos]

omit [CompleteSpace E] in
theorem Active.upper (a : Active hS e V Y p) (hr : 0 < r)
    (b : ∀ x ∈ V.W, ⟪x,mean hS e Y r x⟫ ≤ sin 1 * ‖x‖^2) : p ≤ r := by
  obtain ⟨u,h,t,m⟩ := a.sequence
  have hp := a.pos
  have q : sinc (p⁻¹*r) ≤ sin 1 := le_of_mul_le_mul_right
    (le_of_tendsto_of_tendsto' (m r hr) ((t.pow 2).const_mul _) (fun n => b _ (h n))) (by positivity)
  by_contra! h
  have k : p⁻¹*r < 1 := by rw [inv_mul_lt_iff₀ hp,mul_one]; exact h
  exact not_lt_of_ge q (sinc_low (by positivity) k)

omit [CompleteSpace E] in
theorem Active.lower (a : Active hS e V Y p) (hr : 0 < r)
    (b : ∀ x ∈ V.W, sin 1 * ‖x‖^2 ≤ ⟪x,mean hS e Y r x⟫) : r ≤ p := by
  obtain ⟨u,h,t,m⟩ := a.sequence
  have hp := a.pos
  have q : sin 1 ≤ sinc (p⁻¹*r) := le_of_mul_le_mul_right
    (le_of_tendsto_of_tendsto' ((t.pow 2).const_mul _) (m r hr) (fun n => b _ (h n))) (by positivity)
  by_contra! h
  have k : 1 < p⁻¹*r := by rw [lt_inv_mul_iff₀ hp,mul_one]; exact h
  exact not_lt_of_ge q (sinc_strict k)

omit [CompleteSpace E] in
theorem Active.period (a : Active hS e V Y p) (hr : 0 < r)
    (b : ∀ x ∈ V.W, mean hS e Y (π*r) x = 0) : p ≤ r := by
  obtain ⟨u,h,_,m⟩ := a.sequence
  have hp := a.pos
  have t := m (π*r) (mul_pos pi_pos hr)
  have he : sinc (p⁻¹*(π*r)) * (p^2)^2 = 0 := by
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun n => by simp only [b _ (h n),inner_zero_right]
  by_contra! h
  have k : p⁻¹*(π*r) < π := by
    rw [inv_mul_lt_iff₀ hp,mul_comm p]
    exact mul_lt_mul_of_pos_left h pi_pos
  have hh : 0 < sinc (p⁻¹*(π*r)) := by
    have j : 0 < p⁻¹*(π*r) := by positivity
    rw [sinc_of_ne_zero j.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi j k) j
  exact (by positivity : 0 < sinc (p⁻¹*(π*r)) * (p^2)^2).ne he.symm

theorem inverse (B : Band hS e M Y r) (hr : 0 < r)
    (hx : x ∈ B.piece.W) (d : S.HasD e Y x y) : ‖x‖ ≤ r * ‖y‖ := by
  by_cases ne : x = 0
  · rw [ne,norm_zero]
    positivity
  obtain ⟨_,a⟩ := active (band_gap B hr) hS hx ne
  exact (a.estimate x hx y d).trans (mul_le_mul_of_nonneg_right
    (a.upper hr B.above) (norm_nonneg _))

end QINilpotent.PaperI.Angular
