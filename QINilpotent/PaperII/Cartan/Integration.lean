module

public import QINilpotent.PaperII.Cartan.Pullback
public import QINilpotent.PaperII.Cartan.RankOne
public import QINilpotent.PaperII.Kernel.Rescale

/-! Differentiation under the integral for a smooth family in
exponential coordinates, and the integrated variation formula. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak ContinuousAlternatingMap
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    {F : ℝ → G → G} {T : ℝ → G → L}
    [FiniteDimensional ℝ L]
    {α : Form L (n+1)} (h : Motion e F T)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    {C : Chain L (n+1)} (ζ : Kernel e)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem joint_continuous {Z : Type*} [TopologicalSpace Z] {f : ℝ → G → Z}
    (hf : Continuous (fun p : ℝ × L => f p.1 (e.exp p.2))) :
    Continuous (Function.uncurry f) := by
  simpa only [Function.comp_def,Function.uncurry,id_eq,e.exp.apply_symm_apply] using!
    hf.comp (continuous_fst.prodMk (e.exp.symm.continuous.comp continuous_snd))

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem compact_variation {f d : ℝ → G → ℝ} {K : Set G} (hc : IsCompact K)
    (hf : ContDiff ℝ ∞ (fun p : ℝ × L => f p.1 (e.exp p.2)))
    (hs : ∀ s x, x ∉ K → f s x = 0)
    (hd : ∀ s x, HasDerivAt (fun t => f t x) (d s x) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, d t x ∂μ) t := by
  have cf (s : ℝ) : Continuous (f s) :=
    (joint_continuous hf.continuous).comp (continuous_const.prodMk continuous_id)
  have cd : Continuous (Function.uncurry d) := by
    refine joint_continuous (e := e) ?_
    have eq (s : ℝ) (x : L) : d s (e.exp x) =
        fderiv ℝ (fun p : ℝ × L => f p.1 (e.exp p.2)) (s,x) (1,0) := by
      have a := (hf.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
      exact (hd s (e.exp x)).unique a
    simp only [eq]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  refine compact_integral_derivative μ t cf
    ((cf t).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hc
      (Function.support_subset_iff'.mpr (hs t)))) cd hc ?_ (fun x s => hd s x)
  intro s _ x hx
  have eq : (fun r => f r x) = fun _ => 0 := funext fun r => hs r x hx
  exact (hd s x).unique (eq.symm ▸ hasDerivAt_const s (0 : ℝ))

include H h in
theorem Motion.integral_minor (hC : Cycle e C) (ha : Closed e α) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, ζ.val x * minor C α (jacobian e (F s) x) ∂μ)
      (-(∫ x, fderiv ℝ (minor C α) (jacobian e (F t) x)
        ((gradient e ζ.val x).smulRight (T t x)) ∂μ)) t := by
  let β := fun s => insertion e (F s) (T s) α
  let d := fun s x => ζ.val x * C (exterior e (β s) x)
  have hs : ContDiff ℝ ∞ (ζ.val ∘ e.exp) := test_smooth ζ
  have v := compact_variation (e := e) μ (d := d)
    (f := fun s x => ζ.val x * minor C α (jacobian e (F s) x))
    (test_compact ζ) ((hs.comp contDiff_snd).mul ((minor_smooth C α).comp (h.smooth_space H)))
    (fun s x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
    (fun s x => (C.hasFDerivAt.comp_hasDerivAt s (h.variation H ha s x)).const_mul _) t
  refine v.congr_deriv (eq_neg_of_add_eq_zero_left ?_)
  let b := fun x => fderiv ℝ (minor C α) (jacobian e (F t) x)
        ((gradient e ζ.val x).smulRight (T t x))
  have ct : Continuous (T t) :=
    (joint_continuous (f := T) (h.smooth_time H).continuous).comp
      (continuous_const.prodMk continuous_id)
  have ib : Integrable b μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((minor_smooth C α).continuous_fderiv (by simp)).comp
        ((h.slice t).smooth_jacobian H.smooth).continuous).clm_apply
          (isBoundedBilinearMap_smulRight.continuous.comp
            (((test_smooth ζ).gradient H.smooth).continuous.prodMk ct))
    · apply HasCompactSupport.of_support_subset_isCompact (test_compact ζ)
      refine Function.support_subset_iff'.mpr fun x hx => ?_
      have z := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (gradient e ζ.val)
        from fun a => hx (gradient_support e ζ.val a))
      simp [b,z]
  have sb : smooth e (β t) := h.smooth_insertion H α t
  have ider : Integrable (d t) μ := by
    have a : Continuous (fun x => C (exterior e (β t) x)) := by
      simp only [split H sb,map_add,show ∀ u, C (ce e u) = 0 from hC,add_zero]
      exact C.continuous.comp ((alternatizeUncurryFinCLM ℝ L ℝ).continuous.comp
        (sb.gradient H.smooth).continuous)
    exact ((test_cont ζ).mul a).integrable_of_hasCompactSupport (test_compact ζ).mul_right
  rw [← integral_add ider ib]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
    (stokes H μ hC (u := fun x => ζ.val x • β t x)
      (ContDiff.smul (test_smooth ζ) sb) (test_compact ζ).smul_right)
  intro x
  dsimp only [b]
  rw [Forms.product H (test_smooth ζ) sb,map_add,map_smul,minor_rank_one]
  rfl

end QINilpotent.PaperII.Cartan
