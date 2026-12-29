module

public import QINilpotent.PaperII.PowerSum.Density

/-! Compute a weak derivative of the density in real
coordinates. This allows the same integration by parts on the
source as for real moments. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b : G → ℂ} {f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K A : Set G} {r : G → ℝ} {M : ℝ}
open Area Crossing Complex
variable {T : ℂ →L[ℝ] V}

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem compact (w : Window F U W) (s : Set G) : IsCompact (closure (s ∩ U)) :=
  w.compact.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)

theorem parts (w : Window F U W) (h : Law H μ F s)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (φ : Test e W)
    (d : LocallyLipschitz b) (C : ℂ →L[ℝ] ℝ) (v : V) :
    C (∫ y, field e (i v) φ.val y • weight F (s ∩ U) (signed e D F) b y ∂μ) =
      -(∫ x in s ∩ U, φ.val (F x) * C (Admissible.diff e i b x (H.cofactorField F v x)) ∂μ) := by
  have t := ((test_smooth φ).field (stratifiedLaw H) (i v)).continuous
  have m := h.measurable.inter w.source.measurableSet
  have a : Continuous (fun x => field e (i v) φ.val (F x) • b x) :=
    (t.comp h.lip.continuous).smul d.continuous
  have l := ((signed_local H μ h.lip).smul_continuous a).integrableOn_isCompact (compact w s)
  rw [density H h.lip j m (compact w s) d.continuous t,
    ← C.integral_comp_comm (l.mono_set subset_closure)]
  have r := w.parts h φ (C.lipschitzWith.locallyLipschitz.comp d) v
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm,← eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ (r.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (chain H μ d C.differentiable)] with x k
    rw [k,C.fderiv,LinearMap.comp_apply]
    rfl
  apply congrArg Neg.neg
  simp only [map_smul,smul_eq_mul,Function.comp_apply]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem weak_CR (w : Window F U W) (h : Law H μ F s)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (d : LocallyLipschitz b)
    (p : ∀ᵐ x ∂μ, x ∈ s →
      Admissible.diff e i b x (H.cofactorField F (T I) x) =
        I • Admissible.diff e i b x (H.cofactorField F (T 1) x)) :
    CR μ e i T W (weight F (s ∩ U) (signed e D F) b) := by
  intro φ
  let z (v : V) := ∫ y, field e (i v) φ.val y • weight F (s ∩ U) (signed e D F) b y ∂μ
  have eC (C : ℂ →L[ℝ] ℝ) : C (z (T I)) = C (I • z (T 1)) := by
    let B := C.comp (I • ContinuousLinearMap.id ℝ ℂ)
    change C (z (T I)) = B (z (T 1))
    unfold z
    rw [parts w h j φ d C,parts w h j φ d B]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae p,ae_restrict_mem
      (h.measurable.inter w.source.measurableSet)] with x a m
    rw [a m.1]
    rfl
  exact Complex.ext (eC reCLM) (eC imCLM)

end QINilpotent.PaperII.PowerSum
