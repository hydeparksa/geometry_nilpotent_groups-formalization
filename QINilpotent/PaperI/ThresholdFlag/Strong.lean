module

public import QINilpotent.PaperI.ThresholdFlag.Ergodic
public import QINilpotent.PaperI.ThresholdFlag.Cuts

/-! Strong convergence of the standard projections on the orthogonal complement of the constants. -/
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

theorem Band.rest (hx : x ∈ M.W) :
    ‖B.piece.P x - x‖ ≤ (sin 1)⁻¹ * ‖mean hS e Y r x‖ := by
  have he := B.below _ (M.W.sub_mem hx (B.sub (B.piece.mem x))) (B.piece.rest x)
  rw [norm_sub_rev,le_inv_mul_iff₀ gain]
  by_cases hz : x - B.piece.P x = 0
  · rw [hz,norm_zero,mul_zero]
    exact norm_nonneg _
  have hn := norm_pos_iff.mpr hz
  have h := he.trans (real_inner_le_norm _ _)
  rw [← B.piece.proj_perp,mean_comm] at h
  have k := h.trans (mul_le_mul_of_nonneg_left (proj_norm _ _) (norm_nonneg _))
  rw [B.piece.proj_perp] at k
  exact le_of_mul_le_mul_left (by nlinarith) hn

end Frequency

open Frequency

omit [TopologicalSpace G] in
theorem nested {N M : Space S} (le : N.W ≤ M.W) (x : E) : N.P (M.P x) = N.P x := by
  have hh := N.kill (Submodule.orthogonal_le le (M.rest x))
  rwa [map_sub,sub_eq_zero,eq_comm] at hh

namespace Flag
variable {ι : Type*} [Fintype ι] (F : Flag e S ι)

theorem one_strong (i : ι) (x : E) :
    Tendsto (fun j => (F.band hS j i).piece.P x) atTop (𝓝 ((F.M i).P x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (ergodic hS (F.free i) ((F.M i).mem x)).norm.const_mul (Real.sin 1)⁻¹
  rw [norm_zero,mul_zero] at ht
  apply squeeze_zero (fun j => norm_nonneg _) _ ht
  intro j
  have k := (F.band hS j i).rest ((F.M i).mem x)
  rwa [nested (F.band hS j i).sub] at k

theorem strong (x : E) :
    Tendsto (fun j => (F.cuts hS j).P x) atTop (𝓝 (x - (Space.fixed S ⊤).P x)) := by
  simp_rw [F.proj,← F.cover]
  exact tendsto_finsetSum _ (fun i _ => F.one_strong hS i x)

end Flag

end Threshold

end QINilpotent.PaperI
