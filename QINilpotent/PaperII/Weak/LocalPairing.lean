module

public import QINilpotent.PaperII.Weak.Integration
public import QINilpotent.PaperII.Kernel.Rescale
public import QINilpotent.PaperII.Polynomial.ChartTest
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Separation and differentiation of local test pairings. This common
argument applies to the square-integrable vectors of §3 and to the
components of the target fields of §5. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G : Type*} [Group G] [MetricSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {u w : G → ℝ}

theorem test_pairings_ext [FiniteDimensional ℝ L] (hu : LocallyIntegrable u μ)
    (hw : LocallyIntegrable w μ)
    (eq : ∀ φ : Kernel e, (∫ y, φ.val y * u y ∂μ) = ∫ y, φ.val y * w y ∂μ) :
    u =ᵐ[μ] w := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let ν := μ.map e.exp.symm
  have : IsFiniteMeasureOnCompacts ν := IsFiniteMeasureOnCompacts.map μ e.exp.symm
  have pres : MeasurePreserving e.exp ν μ := by
    refine ⟨e.exp.measurable,?_⟩
    rw [show ν = _ from rfl,Measure.map_map e.exp.measurable e.exp.symm.measurable,
      Homeomorph.self_comp_symm,Measure.map_id]
  have loc {f : G → ℝ} (h : LocallyIntegrable f μ) : LocallyIntegrable (f ∘ e.exp) ν := by
    apply locallyIntegrable_iff.mpr
    intro K hk
    have int := h.integrableOn_isCompact (hk.image e.exp.continuous)
    rw [← pres.map_eq,e.exp.measurableEmbedding.integrableOn_map_iff,
      Set.preimage_image_eq _ e.exp.injective] at int
    exact int
  have push {p : G → Prop} (hp : ∀ᵐ x ∂ν, p (e.exp x)) : ∀ᵐ g ∂μ, p g := by
    rw [← pres.map_eq]
    exact e.exp.measurableEmbedding.ae_map_iff.mpr hp
  apply push
  apply ae_eq_of_integral_contDiff_smul_eq (loc hu) (loc hw)
  intro g sm cp
  let φ : Kernel e := ofChart g sm cp (by simp)
  have ex (p : G → ℝ) : (∫ y, φ.val y * p y ∂μ) = ∫ x, g x • p (e.exp x) ∂ν := by
    rw [integral_chart μ e]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * p (e.exp x))
      (value_ofChart sm cp _ x))
  exact (ex u).symm.trans ((eq φ).trans (ex w))

variable [IsTopologicalGroup G] (law : smoothLaw e)

omit [IsHaarMeasure μ] in
theorem moving_local (v : L) (φ : Kernel e) (hu : LocallyIntegrable u μ) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, (shift law v s φ).val y * u y ∂μ)
      (-(∫ y, (shift law v t (testField law univ v φ)).val y * u y ∂μ)) t := by
  have intTest (η : Kernel e) : Integrable (fun y => η.val y * u y) μ :=
    hu.integrable_smul_left_of_hasCompactSupport (test_cont η) (test_compact η)
  let ψ := testField law univ v φ
  let K := (fun p : ℝ × G => p.2 * e.exp (p.1 • v)) ''
    (closedBall t 1 ×ˢ tsupport ψ.val)
  have hc : IsCompact K :=
    ((isCompact_closedBall t 1).prod (test_compact ψ)).image
      (continuous_snd.mul (e.exp.continuous.comp (continuous_fst.smul continuous_const)))
  obtain ⟨C,hC⟩ := (test_compact ψ).exists_bound_of_continuous (test_cont ψ)
  have int : Integrable (K.indicator fun y => C * ‖u y‖) μ := by
    rw [integrable_indicator_iff hc.measurableSet]
    have hi : Integrable (u : G → ℝ) (μ.restrict K) :=
      hu.integrableOn_isCompact hc
    exact hi.norm.const_mul C
  have bound : ∀ᵐ y ∂μ, ∀ s ∈ closedBall t 1,
      ‖-((Weak.shift law v s ψ).val y * u y)‖ ≤ K.indicator (fun y => C * ‖u y‖) y := by
    filter_upwards with y s h
    rw [norm_neg,norm_mul,Weak.shift_val]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · have hz : ψ.val (y * e.exp ((-s) • v)) = 0 := by
        by_contra hn
        apply hy
        exact ⟨(s,y * e.exp ((-s) • v)),⟨h,subset_tsupport _ hn⟩,by
          dsimp
          rw [mul_assoc,← e.line,neg_add_cancel,zero_smul,e.zero,mul_one]⟩
      rw [indicator_of_notMem hy,hz,norm_zero,zero_mul]
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => (Weak.shift law v s φ).val y * u y)
    (F' := fun s y => -((Weak.shift law v s ψ).val y * u y))
    (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (intTest _).aestronglyMeasurable)
    (intTest _) (intTest _).neg.aestronglyMeasurable
    bound int (ae_of_all _ fun y s _ => by
      simpa only [neg_mul] using (shift_deriv law v s φ y).mul_const (u y))
  simpa only [integral_neg] using! der.2

end QINilpotent.PaperII.Weak
