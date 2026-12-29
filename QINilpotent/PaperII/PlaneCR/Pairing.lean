module

public import QINilpotent.PaperII.PlaneCR.Bounds

/-! The integral against a fixed test is differentiable in the
translation parameter. Its two real derivatives are obtained by
moving the appropriate horizontal derivative onto the test. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {m n : G → ℂ}

noncomputable def pair (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (T : ℂ →L[ℝ] V) (a : G → ℝ) (m : G → ℂ) (z : ℂ) :=
  ∫ x, a x • m (sheet e i T x z) ∂μ

omit [SecondCountableTopology G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [LocallyCompactSpace G] in
theorem pairing (H : Stratified e D i c) (p : Flat e i T)
    (μ : Measure G) [IsHaarMeasure μ] (a : G → ℝ) (m : G → ℂ) :
    pair μ e i T a m = fun z => ∫ x, term e i T a m z x ∂μ := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  funext z
  rw [← integral_mul_right_eq_self (term e i T a m z) (e.exp (i (T z)))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    change a x • m (sheet e i T x z) = a (sheet e i T (sheet e i T x z) (-z)) • m _
    rw [add p H.smooth,add_neg_cancel,zero]
    rfl)

omit [SecondCountableTopology G] in
theorem pair_deriv (H : Stratified e D i c) (p : Flat e i T)
    (φ : Test e U) (l : Integrable m μ) (z : ℂ) :
    ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt (pair μ e i T φ.val m) B z ∧ ∀ u,
      B u = -(∫ x, field e (i (T u)) (slide e i T φ.val z) x • m x ∂μ) := by
  rw [pairing H p]
  obtain ⟨C,b⟩ := bound H p φ
  have t := term_int i T H.smooth φ l
  obtain ⟨k,d⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := term e i T φ.val m) univ_mem (fun z _ => (t z).aestronglyMeasurable) (t z)
    (measurable_rate i T H.smooth (test_smooth φ) l z)
    (ae_of_all _ fun x u _ => b m x u z) (l.norm.const_mul C)
    (ae_of_all _ fun x => (derivative p H.smooth (test_smooth φ) z x).smul_const (m x))
  refine ⟨_,d,fun u => ?_⟩
  rw [ContinuousLinearMap.integral_apply k,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [rate,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    show (-linear i T) u = -(linear i T u) from rfl,map_neg,neg_smul,field]
  rfl

def CR (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (W : Set G) (m : G → ℂ) : Prop :=
  ∀ φ : Test e W, (∫ x, field e (i (T I)) φ.val x • m x ∂μ) =
    I • ∫ x, field e (i (T 1)) φ.val x • m x ∂μ

omit [SecondCountableTopology G] in
theorem CR.pair (h : CR μ e i T W m) (H : Stratified e D i c) (p : Flat e i T)
    (l : Integrable m μ) (b : Room e i T U W R) (φ : Test e U) :
    DifferentiableOn ℂ (PlaneCR.pair μ e i T φ.val m) (closedBall 0 R) := by
  intro z hz
  obtain ⟨B,hB,d⟩ := pair_deriv H p φ l z
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hB.differentiableAt,?_⟩
  rw [hB.fderiv,d,d,smul_neg]
  exact congrArg Neg.neg (h (b.test p H.smooth φ hz))

end QINilpotent.PaperII.PlaneCR
