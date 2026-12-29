module

public import QINilpotent.PaperI.EstimateEnergy.Smoothing
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Differentiating a family of tests against a distribution. We use
the average derivative on a segment. Its slices vary continuously in
Schwartz space, so the resulting scalar function has a genuine Fréchet
derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (W : 𝓢(L,ℝ) →L[ℝ] ℝ)

theorem slice_local [FiniteDimensional ℝ E] {P : E → 𝓢(L,ℝ)}
    (sm : ContDiff ℝ ∞ (fun z : E × L => P z.1 z.2))
    {K : Set L} (ck : IsCompact K) (supp : ∀ a x, x ∉ K → P a x = 0) :
    Continuous P := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let χ : ContDiffBump a := ⟨1,2,one_pos,by norm_num⟩
  let g (z : E × L) := χ z.1 * P z.1 z.2
  have sg : ContDiff ℝ ∞ g := (χ.contDiff.comp contDiff_fst).mul sm
  have cg : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport.isCompact.prod ck) ?_
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      by_contra fun h => right_ne_zero_of_mul hz (supp _ _ h)⟩
  apply (slice_continuous (cg.toSchwartzMap sg)).continuousAt.congr
  filter_upwards [closedBall_mem_nhds a zero_lt_one] with y hy
  ext x
  change χ y * P y x = P y x
  rw [χ.one_of_mem_closedBall hy,one_mul]

variable {f : E × L → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (x : E)

noncomputable def segment (f : E × L → ℝ) (x y : E) (z : L) :=
  (fderiv ℝ (fun u => straightAverage f u (y-x,0)) (x,z)).comp
    (ContinuousLinearMap.inl ℝ E L)

include hf in
theorem segment_smooth : ContDiff ℝ ∞ (fun p : E × L => segment f x p.1 p.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : E × L => fun u : E × L =>
      straightAverage f u (p.1-x,0))) :=
    (straight_smooth hf).comp (contDiff_snd.prodMk
      ((contDiff_fst.fst.sub contDiff_const).prodMk contDiff_const))
  exact (h.fderiv (contDiff_const.prodMk contDiff_snd) (by simp)).clm_comp contDiff_const

include cf in
theorem segment_support (y : E) (z : L) (hz : z ∉ Prod.snd '' tsupport f) :
    segment f x y z = 0 := by
  have ho : IsClosed (Prod.snd '' tsupport f) := (cf.isCompact.image continuous_snd).isClosed
  have h : (fun u => straightAverage f u (y-x,0)) =ᶠ[𝓝 (x,z)] 0 := by
    filter_upwards [(continuous_snd.continuousAt (x := (x,z))).eventually
      (ho.isOpen_compl.mem_nhds hz)] with u hu
    have hu' : u.2 ∉ Prod.snd '' tsupport f := hu
    have e (t : ℝ) : f (u + t • (y-x,0)) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hu' ⟨_,h,by simp⟩)
    simp only [straightAverage,e,integral_zero,Pi.zero_apply]
  rw [segment,h.fderiv_eq]
  simp

noncomputable def sectionTest (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (x y v : E) : 𝓢(L,ℝ) := by
  let g (z : L) := segment f x y z v
  have sm : ContDiff ℝ ∞ g :=
    ((segment_smooth hf x).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have cp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (cf.isCompact.image continuous_snd) ?_
    intro z hz
    by_contra hn
    exact hz (by simp [g,segment_support cf x y z hn])
  exact cp.toSchwartzMap sm

variable [FiniteDimensional ℝ E]

noncomputable def pairedSlope (W : 𝓢(L,ℝ) →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (x y : E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => W (sectionTest hf cf x y v)
    map_add' := by
      intro v w
      rw [← map_add]
      congr 1
      ext z
      exact map_add (segment f x y z) v w
    map_smul' := by
      intro t v
      rw [RingHom.id_apply,← map_smul]
      congr 1
      ext z
      exact map_smul (segment f x y z) t v }

theorem slope_continuous : Continuous (pairedSlope W hf cf x) := by
  apply continuous_clm_apply.mpr
  intro v
  apply W.continuous.comp (f := fun y => sectionTest hf cf x y v)
  apply slice_local _ (cf.isCompact.image continuous_snd)
  · intro y z hz
    change segment f x y z v = 0
    rw [segment_support cf x y z hz]
    rfl
  · exact (segment_smooth hf x).clm_apply contDiff_const

theorem increment (y : E) :
    W (sliceMap (cf.toSchwartzMap hf) y) - W (sliceMap (cf.toSchwartzMap hf) x) =
      pairedSlope W hf cf x y (y-x) := by
  rw [← map_sub]
  change _ = W (sectionTest hf cf x y (y-x))
  congr 1
  ext z
  change f (y,z) - f (x,z) = segment f x y z (y-x)
  have he := straight_derivative hf (x,z) (y-x,0)
  rw [show (x,z)+(y-x,0) = (y,z) by ext <;> simp] at he
  exact he.symm

theorem slice_derivative :
    HasFDerivAt (fun y => W (sliceMap (cf.toSchwartzMap hf) y)) (pairedSlope W hf cf x x) x := by
  rw [hasFDerivAt_iff_tendsto]
  have h := ((slope_continuous W hf cf x).continuousAt (x := x)).tendsto
  have t := (h.sub_const (pairedSlope W hf cf x x)).norm
  rw [sub_self,norm_zero] at t
  apply squeeze_zero' _ _ t
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards with y
  rw [increment]
  by_cases hn : y-x = 0
  · simp [hn]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_comm]
  exact (pairedSlope W hf cf x y - pairedSlope W hf cf x x).le_opNorm _

omit [FiniteDimensional ℝ E] in
theorem section_diag (v : E) (z : L) :
    sectionTest hf cf x x v z = fderiv ℝ f (x,z) (v,0) := by
  change segment f x x z v = _
  have eq : (fun u => straightAverage f u (x-x,0)) = f := by
    funext a
    rw [show (x-x,(0:L)) = 0 by ext <;> simp]
    simp [straightAverage]
  rw [segment,eq]
  rfl

include hf cf in
theorem slice_smooth :
    ContDiff ℝ ∞ (fun x => W (sliceMap (cf.toSchwartzMap hf) x)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact W.continuous.comp (slice_continuous _)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (slice_derivative W hf cf x).differentiableAt,by simp,fun v => ?_⟩
    let g (p : E × L) := fderiv ℝ f p (v,0)
    have sm : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have cp : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact cf.isCompact ?_
      intro p hp
      exact tsupport_fderiv_subset ℝ (f := f) (subset_tsupport _ (show fderiv ℝ f p ≠ 0 from
        fun h => hp (by simp [g,h])))
    convert ih sm cp using 1
    funext x
    rw [(slice_derivative W hf cf x).fderiv]
    exact congrArg W (show sectionTest hf cf x x v = sliceMap (cp.toSchwartzMap sm) x from
      SchwartzMap.ext (fun z => section_diag hf cf x v z))

end QINilpotent.PaperI.Estimates.Heat.Energy
