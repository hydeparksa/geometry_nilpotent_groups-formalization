module

public import QINilpotent.PaperI.EstimateEnergy.Segment
public import QINilpotent.PaperI.EstimateEnergy.Moment

/-! Localise in the output variable before pairing a translated compact test with a distribution. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

variable (φ : Kernel e) (W : 𝓢(L,ℝ) →L[ℝ] ℝ)

theorem local_window (x : L) :
    ∃ (f : L × L → ℝ) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f),
      ∀ᶠ y in 𝓝 x, window C (asSchwartz φ) y = sliceMap (cf.toSchwartzMap hf) y := by
  let χ : ContDiffBump x := ⟨1,2,one_pos,by norm_num⟩
  let f (z : L × L) := χ z.1 * value φ (e.product (z.1,-z.2))
  have hf : ContDiff ℝ ∞ f := (χ.contDiff.comp contDiff_fst).mul
    ((value_smooth φ).comp (C.smooth.comp (contDiff_fst.prodMk contDiff_snd.neg)))
  have cf : HasCompactSupport f := by
    let B (p : L × L) := (p.1,e.product (-p.2,p.1))
    have hB : Continuous B := continuous_fst.prodMk
      (C.smooth.continuous.comp (continuous_snd.neg.prodMk continuous_fst))
    refine HasCompactSupport.of_support_subset_isCompact
      ((χ.hasCompactSupport.isCompact.prod (value_compact φ).isCompact).image hB) ?_
    intro z hz
    refine ⟨(z.1,e.product (z.1,-z.2)),⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩,Prod.ext rfl (prod_flip e _ _)⟩
  refine ⟨f,hf,cf,?_⟩
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
  ext z
  change value φ (e.product (y,-z)) = χ y * value φ (e.product (y,-z))
  rw [χ.one_of_mem_closedBall hy,one_mul]

theorem leftSmooth_contDiff : ContDiff ℝ ∞ (leftSmooth C (asSchwartz φ) W) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨f,hf,cf,eq⟩ := local_window C φ x
  apply (slice_smooth W hf cf).contDiffAt.congr_of_eventuallyEq
  exact eq.mono fun y hy => congrArg W hy

/-- A pointwise calculation along a smooth path suffices. -/
theorem along {γ : ℝ → L} (hg : DifferentiableAt ℝ γ 0) {U : 𝓢(L,ℝ)}
    (h : ∀ z, HasDerivAt (fun t => window C (asSchwartz φ) (γ t) z) (U z) 0) :
    HasDerivAt (fun t => leftSmooth C (asSchwartz φ) W (γ t)) (W U) 0 := by
  obtain ⟨f,hf,cf,eq⟩ := local_window C φ (γ 0)
  have he := hg.continuousAt.eventually eq
  have heq : U = sectionTest hf cf (γ 0) (γ 0) (deriv γ 0) := by
    ext z
    rw [section_diag]
    have p := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (hg.hasDerivAt.prodMk (hasDerivAt_const (0:ℝ) z))
    apply (h z).unique
    apply p.congr_of_eventuallyEq
    exact he.mono fun t ht => congrArg (fun u : 𝓢(L,ℝ) => u z) ht
  rw [heq]
  apply ((slice_derivative W hf cf _).comp_hasDerivAt 0 hg.hasDerivAt).congr_of_eventuallyEq
  exact he.mono fun t ht => congrArg W ht

/-- Differentiating along left multiplication differentiates the kernel.
Reflect the output so that we can use the left frame throughout. -/
theorem reflected_derivative (v : L) :
    leftDeriv e v (fun x => leftSmooth C (asSchwartz φ) W (-x)) =
      fun x => leftSmooth C (asSchwartz (OrthogonalAction.diff C.smooth v φ)) W (-x) := by
  funext x
  apply (left_at C.smooth ((leftSmooth_contDiff C φ W).comp contDiff_neg) v x).unique
  refine along C φ W (γ := fun t => -e.product (x,t • v)) ?_ ?_
  · exact ((C.smooth.differentiable (by simp)).comp
      (differentiable_const _ |>.prodMk (differentiable_id.smul_const v))).neg _
  intro z
  simp only [window_apply,product_neg,prod_assoc,← rightS_test C v φ]
  exact rightS_at C v _ _

/-- Left invariant derivatives commute with left smoothing. -/
theorem smooth_derivative (v : L) :
    leftDeriv e v (leftSmooth C (asSchwartz φ) W) =
      leftSmooth C (asSchwartz φ) (-(W.comp (leftS C v))) := by
  funext x
  apply (left_at C.smooth (leftSmooth_contDiff C φ W) v x).unique
  change HasDerivAt _ (-(W _)) _
  rw [← map_neg]
  refine along C φ W (γ := fun t => e.product (x,t • v)) ?_ ?_
  · exact ((C.smooth.differentiable (by simp)).comp
      (differentiable_const _ |>.prodMk (differentiable_id.smul_const v))) _
  intro z
  have hw := leftS_at C v (window C (asSchwartz φ) x) z
  rw [← neg_zero (G := ℝ)] at hw
  have d := hw.comp (0:ℝ) (show HasDerivAt (fun t : ℝ => -t) (-1) 0 from
    (hasDerivAt_id' (0:ℝ)).neg)
  simpa only [Function.comp_def,window_apply,product_neg,neg_smul,neg_neg,prod_assoc,
    mul_neg_one,neg_zero,_root_.neg_apply] using! d

end QINilpotent.PaperI.Estimates.Heat.Energy
