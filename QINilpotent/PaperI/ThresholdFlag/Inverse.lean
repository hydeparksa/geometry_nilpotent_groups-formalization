module

public import QINilpotent.PaperI.ThresholdFlag.Band

/-! Moving a cut vector over one threshold interval controls its norm. This supplies both the bounded inverse estimate and the sharper growth bound. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
namespace Frequency
variable {x y : E} {r t : ℝ} {M : Space S}
open Real
variable {hS} (B : Band hS e M Y r) {z : ℝ}

noncomputable def factor := (1 - sin 1)⁻¹
theorem factor_pos : 0 < factor := inv_pos.mpr gap

variable {K : ℝ}

theorem mean_move (hS : S.Strong) (hr : 0 < r)
    (bound : ∀ t ∈ Icc (0:ℝ) r, ‖S.T (e.exp (t • Y)) x - x‖ ≤ K) :
    ‖x - mean hS e Y r x‖ ≤ K := by
  let f := fun t : ℝ => S.T (e.exp (t • Y)) x
  have hc : Continuous f := line_cont hS e Y x
  have eq : x - mean hS e Y r x = (2*r)⁻¹ • (∫ t in -r..r, x - f t) := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-r) 0) (hc.intervalIntegrable 0 r)
    rw [intervalIntegral.integral_symm,neg_add_eq_sub] at hh
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const,← hh,smul_sub,sub_neg_eq_add,← two_mul,
      inv_smul_smul₀ (by positivity : 2*r ≠ 0)]
    rfl
  have h (t) (ht : t ∈ uIoc (-r) r) : ‖x - f t‖ ≤ K := by
    rw [uIoc_of_le (by linarith : -r ≤ r)] at ht
    rcases le_total 0 t with hp|hn
    · rw [norm_sub_rev]
      exact bound _ ⟨hp,ht.2⟩
    have k := bound (-t) ⟨neg_nonneg.mpr hn,neg_le.mpr ht.1.le⟩
    rw [neg_smul,e.neg,← S.norm (e.exp (t • Y)),map_sub,S.apply_inv] at k
    exact k
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  have k := intervalIntegral.norm_integral_le_of_norm_le_const h
  rwa [sub_neg_eq_add,← two_mul,abs_of_pos (by positivity : 0 < 2*r),mul_comm] at k

namespace Band
include B

theorem control (hr : 0 < r) (hx : x ∈ B.piece.W)
    (bound : ∀ t ∈ Icc (0:ℝ) r, ‖S.T (e.exp (t • Y)) x - x‖ ≤ K) :
    ‖x‖ ≤ factor * K := by
  by_cases zero : x = 0
  · have hh := (norm_nonneg _).trans (bound 0 ⟨le_rfl,hr.le⟩)
    rw [zero,norm_zero]
    exact mul_nonneg factor_pos.le hh
  have h := (real_inner_le_norm x (x - mean hS e Y r x)).trans
    (mul_le_mul_of_nonneg_left (mean_move hS hr bound) (norm_nonneg x))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  rw [factor,le_inv_mul_iff₀ gap]
  exact le_of_mul_le_mul_left (by nlinarith [B.above _ hx]) (norm_pos_iff.mpr zero)

theorem inverse (hr : 0 < r) (hx : x ∈ B.piece.W) (d : S.HasD e Y x y) :
    ‖x‖ ≤ factor * r * ‖y‖ := by
  rw [mul_assoc]
  refine B.control hr hx fun t ht => ?_
  rw [← inc_primitive hS d]
  exact (inc_norm Y y t).trans
    (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg ht.1]; exact ht.2) (norm_nonneg _))

end Band

end Frequency

end Threshold

end QINilpotent.PaperI
