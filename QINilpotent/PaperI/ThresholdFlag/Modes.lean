module

public import QINilpotent.PaperI.ThresholdFlag.Band

/-! For a pure Fourier mode the cut acts by zero or the identity, with equality at the threshold retained. -/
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

def Mode (e : ExpChart G L) (S : Action G E) (Y : L) (x : E) (z : ℝ) :=
  ∀ t : ℝ, S.T (e.exp (t • Y)) x + S.T (e.exp ((-t) • Y)) x = (2 * cos (z*t)) • x

theorem eigenvalue (hS : S.Strong) (fourier : Mode e S Y x z) (hr : 0 < r) :
    mean hS e Y r x = sinc (|z| * r) • x := by
  let f := fun t : ℝ => S.T (e.exp (t • Y)) x
  have hc : Continuous f := line_cont hS e Y x
  have eq : inc e S Y x r - inc e S Y x (-r) = ∫ t : ℝ in 0..r, (2 * cos (z*t)) • x := by
    unfold Mode at fourier
    simp_rw [← fourier]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => S.T (e.exp ((-t) • Y)) x) from
        hc.comp continuous_neg).intervalIntegrable _ _)]
    change _ = _ + ∫ t : ℝ in 0..r, f (-t)
    rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm 0 (-r),
      ← sub_eq_add_neg]
    rfl
  rw [mean_apply,eq,intervalIntegral.integral_smul_const,smul_smul,cos_average _ hr]

namespace Band

theorem low (hr : 0 < r) (fourier : Mode e S Y x z) (lt : |z| * r < 1) :
    B.piece.P x = 0 := by
  have eq : mean hS e Y r (B.piece.P x) = sinc (|z| * r) • B.piece.P x := by
    rw [mean_comm,eigenvalue hS fourier hr,map_smul]
  have h := B.above _ (B.piece.mem x)
  rw [eq,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  by_contra hn
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (sinc_low (by positivity) lt)
    (pow_pos (norm_pos_iff.mpr hn) 2))) h

theorem high (hr : 0 < r) (hx : x ∈ M.W) (fourier : Mode e S Y x z)
    (le : 1 ≤ |z| * r) : B.piece.P x = x := by
  have eq := eigenvalue hS fourier hr
  rcases (sinc_high le).eq_or_lt with he|hl
  · rw [he] at eq
    exact B.piece.eq (B.edge _ hx eq)
  have he : mean hS e Y r (x - B.piece.P x) = sinc (|z| * r) • (x - B.piece.P x) := by
    rw [map_sub,mean_comm,eq,map_smul,smul_sub]
  have h := B.below _ (M.W.sub_mem hx (B.sub (B.piece.mem _))) (B.piece.rest x)
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  apply Eq.symm
  apply sub_eq_zero.mp
  by_contra hn
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hl (pow_pos (norm_pos_iff.mpr hn) 2))) h

end Band

end Frequency

end Threshold

end QINilpotent.PaperI
