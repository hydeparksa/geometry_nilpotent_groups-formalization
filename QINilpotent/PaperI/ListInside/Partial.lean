module

public import QINilpotent.PaperI.ListInside.Ramp

/-! Ordinary derivatives along a basis vector, with control of support
and of the remaining test seminorm. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable {K : Set L} {A B : ℝ} {m : ℕ}

theorem partial_support (v : L) (hs : Supported K φ) : Supported K (ordinary v φ) := by
  have eq : value (ordinary v φ) = fun x => fderiv ℝ (value φ) x v :=
    funext (ordinary_value v φ)
  rw [Supported,eq]
  exact (tsupport_fderiv_apply_subset ℝ v).trans hs

theorem partial_bound (v : L) (h : SmallTest (m+1) A φ) :
    SmallTest m (‖v‖*A) (ordinary v φ) := by
  intro j hj x
  have eq : value (ordinary v φ) = fun x => fderiv ℝ (value φ) x v :=
    funext (ordinary_value v φ)
  rw [eq]
  apply (norm_iteratedFDeriv_clm_apply_const
    ((value_smooth φ).fderiv_right (m := j) (by simp)).contDiffAt le_rfl).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.succ_le_succ hj) x) (norm_nonneg _)

theorem partial_line (φ : Kernel e) (x v : L) (t : ℝ) :
    HasDerivAt (fun r : ℝ => value φ (x + r • v))
      (value (ordinary v φ) (x + t • v)) t := by
  rw [ordinary_value]
  have h := ((value_smooth φ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id' t).smul_const v).const_add x)
  simpa only [one_smul,Function.comp_def] using h

theorem partial_ramp (φ : Kernel e) (x v : L) {r : ℝ} (hr : r ∈ Icc (-B) B)
    (hs : Supported K φ) (out : x + (-B) • v ∉ K) :
    value φ (x + r • v) = ∫ t : Icc (-B) B,
      max (r-t.val) 0 * value (ordinary v (ordinary v φ)) (x + t.val • v) ∂segmentMeasure B := by
  apply ramp_formula (partial_line φ x v) (partial_line (ordinary v φ) x v)
    ((value_smooth _).continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))) hr
  · exact image_eq_zero_of_notMem_tsupport (fun h => out (hs h))
  exact image_eq_zero_of_notMem_tsupport (fun h => out (partial_support v hs h))

end QINilpotent.PaperI.Transfer
