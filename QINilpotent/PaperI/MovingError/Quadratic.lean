module

public import QINilpotent.PaperI.MovingError.Advance

/-! The quadratic remainder is uniform in compact families of parameters. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem quadratic {f : ℝ × E → M} (h : ContDiff ℝ 2 f) {K : Set E} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      HasDerivAt (fun t => f (t,z)) 0 0 → ∀ t ∈ Icc (0:ℝ) 1,
      dist (f (t,z)) (f (0,z)) ≤ C * t^2 := by
  let d (p : ℝ × E) := fderiv ℝ f p (1,0)
  have hc : ContDiff ℝ 1 d :=
    (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const
  obtain ⟨C,hC⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hk)
  refine ⟨C,C.coe_nonneg,fun z hz h₀ t ht => ?_⟩
  have hd (u : ℝ) : HasDerivAt (fun r => f (r,z)) (d (u,z)) u :=
    (h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const _ z))
  have eq := (hd 0).unique h₀
  have bd (u) (hu : u ∈ Icc 0 t) : ‖d (u,z)‖ ≤ (C:ℝ)*t := by
    have hh := hC.dist_le_mul (u,z) ⟨⟨hu.1,hu.2.trans ht.2⟩,hz⟩
      (0,z) ⟨⟨le_rfl,zero_le_one⟩,hz⟩
    rw [eq,dist_zero_right,Prod.dist_eq,dist_zero_right,dist_self,
      max_eq_left (norm_nonneg _),Real.norm_of_nonneg hu.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hu.2 C.coe_nonneg)
  have est := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) bd (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [dist_eq_norm,sq,← mul_assoc]
  simpa only [sub_zero,Real.norm_of_nonneg ht.1] using est

end QINilpotent.PaperI.Moving
