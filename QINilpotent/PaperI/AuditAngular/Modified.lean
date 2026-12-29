module

public import QINilpotent.PaperI.AuditAngular.Period
public import QINilpotent.PaperI.ExampleStrips.Theorem

/-! The exact modified projections of Paper I §19 retain the angular cutoff at scale j and discard all nonconstant periodic vectors of widths larger than j. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open Heis Real
open Threshold (radius)
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal Pointwise

theorem widths (i j : ℕ) : (R i ≤ (j:ℝ) ↔ i < centre j) ∧ (i < centre j → R i < radius j) := by
  by_cases z : j = 0
  · subst j
    simp [centre,(pos i).not_ge]
  have h : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr z
  have sm (hi : i < centre j) : R i < (j:ℝ) := by
    refine (upper i).trans_le ?_
    have lt : 2^(i+1) ≤ j := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
      (Nat.pow_log_le_self 2 z)
    exact_mod_cast lt
  rw [radius_eq h]
  refine ⟨⟨fun hq => ?_,fun hi => (sm hi).le⟩,sm⟩
  exact lt_of_not_ge fun hi =>
    not_lt_of_ge ((increasing.monotone hi).trans hq) (at_centre j h).1

theorem centre_tendsto : Tendsto centre atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (2^i : ℕ)] with j hj
  exact Nat.le_log_of_pow_le (by decide) hj

variable (A : Law R)

noncomputable def clipped (j : ℕ) : Space A.S :=
  (A.standard j).meet (A.allowed (centre j))

theorem clipped_mono : Monotone fun j => (clipped A j).W :=
  fun _ _ h => inf_le_inf (Angular.monotone A.flag A.strong h)
    (A.increasing (Nat.log_mono_right h))

theorem clipped_sub (j : ℕ) : (clipped A j).W ≤ (A.standard j).W := inf_le_left

theorem clipped_iff (j : ℕ) (u : Hilbert A.μ) :
    u ∈ (clipped A j).W ↔ u ∈ (A.standard j).W ∧
      ∀ i, (j:ℝ) < R i → u ∈ (A.modes i).Wᗮ := by
  have e (i) : centre j ≤ i ↔ (j:ℝ) < R i := by
    rw [← not_lt,← (widths i j).1,not_le]
  change u ∈ (A.standard j).W ∧ u ∈ (A.allowed (centre j)).W ↔ _
  simp only [A.allowed_mem,e]

theorem clipped_proj (j : ℕ) (u : Hilbert A.μ) :
    (clipped A j).P u = (A.standard j).P ((A.allowed (centre j)).P u) := by
  let M := A.standard j
  let N := A.allowed (centre j)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨M.mem _,A.allowed_maps _ _ (N.mem _)⟩
  intro w hw
  change ⟪u - M.P (N.P u),w⟫ = 0
  rw [inner_sub_left,M.symm,M.eq hw.1,N.symm,N.eq hw.2,sub_self]

theorem clipped_admissible (j : ℕ) : Admissible e (clipped A j) := by
  have h := A.common.cut j
  refine ⟨(clipped_sub A j).trans h.free,fun α hα => ?_⟩
  obtain ⟨p,_,d⟩ := h.solve α hα
  refine ⟨_,(clipped A j).mem p,fun a => ?_⟩
  have hd := (d a).proj (clipped A j)
  rwa [Threshold.nested (clipped_sub A j)] at hd

theorem clipped_common : Common e (clipped A) := by
  refine ⟨clipped_admissible A,fun u => ?_⟩
  have he : Tendsto (fun j => (clipped A j).P u - (A.standard j).P u) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      ?_ (tendsto_iff_norm_sub_tendsto_zero.mp ((A.approximates ge irr u).comp centre_tendsto)))
    intro j
    rw [clipped_proj,← map_sub]
    exact Threshold.proj_norm _ _
  simpa only [sub_add_cancel,zero_add] using he.add (A.common.strong u)

end QINilpotent.PaperI.Examples.Strips
