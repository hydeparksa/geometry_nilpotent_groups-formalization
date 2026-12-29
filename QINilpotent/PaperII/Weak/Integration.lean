module

public import QINilpotent.PaperII.Weak.Translate
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation against a moving compact test. Right invariance
identifies the resulting weak derivative with an ordinary continuous
directional derivative whenever the latter exists. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Metric

variable {G L : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ]

theorem compact_integral_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [SecondCountableTopologyEither G Y] {F d : ℝ → G → Y} (t : ℝ)
    (cf : ∀ s, Continuous (F s)) (hf : Integrable (F t) ρ)
    (cd : Continuous (Function.uncurry d)) {K : Set G} (hc : IsCompact K)
    (supp : ∀ s ∈ closedBall t 1, ∀ y ∉ K, d s y = 0)
    (der : ∀ y s, HasDerivAt (fun r => F r y) (d s y) s) :
    HasDerivAt (fun s => ∫ y, F s y ∂ρ) (∫ y, d t y ∂ρ) t := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hc).exists_bound_of_continuousOn
    cd.continuousOn
  have int : Integrable (K.indicator fun _ => C) ρ :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  have hdt : Continuous (d t) :=
    cd.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds t zero_lt_one) (Eventually.of_forall fun s => (cf s).aestronglyMeasurable)
    hf hdt.aestronglyMeasurable ?_ int (Eventually.of_forall fun y s _ => der y s)).2
  filter_upwards with y s hs
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy]
    exact hC (s,y) ⟨hs,hy⟩
  · rw [Set.indicator_of_notMem hy,supp s hs y hy,norm_zero]

variable [Group G] [IsTopologicalGroup G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : smoothLaw e)

theorem moving_vector {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [SecondCountableTopologyEither G Y]
    (f : C(G, Y)) (v : L) (φ : Test e Set.univ) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, (shift law v s φ).val y • f y ∂ρ)
      (∫ y, -(shift law v t (testField law Set.univ v φ)).val y • f y ∂ρ) t := by
  let ψ := testField law Set.univ v φ
  let K := (fun p : ℝ × G => p.2 * e.exp (p.1 • v)) ''
    (closedBall t 1 ×ˢ tsupport ψ.val)
  have hc : IsCompact K :=
    ((isCompact_closedBall t 1).prod (test_compact ψ)).image
      (continuous_snd.mul (e.exp.continuous.comp (continuous_fst.smul continuous_const)))
  let d := fun s y => -(shift law v s ψ).val y • f y
  have cd : Continuous (Function.uncurry d) :=
    ((test_cont ψ).comp (continuous_snd.mul (e.exp.continuous.comp
      (continuous_fst.neg.smul continuous_const)))).neg.smul (f.continuous.comp continuous_snd)
  have hs : ∀ s ∈ closedBall t 1, ∀ y ∉ K, d s y = 0 := by
    intro s h y hy
    have hz : ψ.val (y * e.exp ((-s) • v)) = 0 := by
      by_contra hn
      apply hy
      exact ⟨(s,y * e.exp ((-s) • v)),⟨h,subset_tsupport _ hn⟩,by
        dsimp
        rw [mul_assoc,← e.line,neg_add_cancel,zero_smul,e.zero,mul_one]⟩
    simp only [d,shift_val,hz,neg_zero,zero_smul]
  exact compact_integral_derivative ρ (F := fun s y => (shift law v s φ).val y • f y) t
    (fun s => (test_cont _).smul f.continuous)
    (((test_cont _).smul f.continuous).integrable_of_hasCompactSupport (test_compact _).smul_right)
    cd hc hs (fun y s => (shift_deriv law v s φ y).smul_const (f y))

theorem moving_test (f : C(G, ℝ)) (v : L) (φ : Test e Set.univ) (t : ℝ) :
    HasDerivAt (fun s => regular ρ e Set.univ f (shift law v s φ))
      (weakField law Set.univ v (regular ρ e Set.univ f) (shift law v t φ)) t := by
  have hi := moving_vector ρ law f v φ t
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hi
  rw [weakField_apply,shift_commute]
  simpa only [regular_apply,smul_eq_mul,neg_mul,integral_neg,Complex.ofRealCLM_apply,Complex.ofReal_neg,
    Function.comp_def] using! h

variable [IsMulRightInvariant ρ]

theorem regular_derivative (v : L) {f g : C(G, ℝ)}
    (hd : ∀ x (t : ℝ), HasDerivAt (fun s : ℝ => f (x * e.exp (s • v))) (g (x * e.exp (t • v))) t) :
    weakField law Set.univ v (regular ρ e Set.univ f) = regular ρ e Set.univ g := by
  apply LinearMap.ext
  intro φ
  have hf (s : ℝ) : Continuous (fun x => f (x * e.exp (s • v))) :=
    f.continuous.comp (continuous_id.mul continuous_const)
  let d := fun (s : ℝ) x => φ.val x * g (x * e.exp (s • v))
  have cd : Continuous (Function.uncurry d) :=
    ((test_cont φ).comp continuous_snd).mul (g.continuous.comp
      (continuous_snd.mul (e.exp.continuous.comp (continuous_fst.smul continuous_const))))
  have hs : ∀ s ∈ closedBall (0 : ℝ) 1, ∀ x ∉ tsupport φ.val, d s x = 0 :=
    fun s _ x h => by simp [d,image_eq_zero_of_notMem_tsupport h]
  have hi := compact_integral_derivative ρ
    (F := fun (s : ℝ) x => φ.val x * f (x * e.exp (s • v))) 0
    (fun s => (test_cont φ).mul (hf s)) (test_integrable ρ φ (hf 0)) cd (test_compact φ) hs
    (fun x s => (hd x s).const_mul (φ.val x))
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hi
  have h' := moving_test ρ law f v φ 0
  simp only [regular_shift,shift_zero] at h'
  apply h'.unique
  simpa only [regular_apply,d,zero_smul,e.zero,mul_one,Complex.ofRealCLM_apply,Function.comp_def]
    using! h

end QINilpotent.PaperII.Weak
