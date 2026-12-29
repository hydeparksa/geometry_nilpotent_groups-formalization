module

public import QINilpotent.PaperII.PowerSum.Stationary

/-! Complex densities for continuous weights. Each real
coordinate is given by the signed area formula. -/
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

noncomputable def weight (F : G → G) (A : Set G) (r : G → ℝ) (b : G → ℂ) :=
  total F A (fun x => sign (r x) • b x)

theorem coordinate (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet A) (k : IsCompact (closure A))
    (h : Continuous b) (C : ℂ →L[ℝ] ℝ) :
    Integrable (fun y => C (weight F A (signed e D F) b y)) μ ∧
    (∫ x in A, C (b x) * signed e D F x ∂μ) =
      ∫ y, C (weight F A (signed e D F) b y) ∂μ := by
  have v := C.continuous.comp h
  obtain ⟨M,t⟩ := k.exists_bound_of_continuousOn v.continuousOn
  obtain ⟨q,z⟩ := Area.formula H l j m k v.measurable (M := M)
    (fun x hx => t x (subset_closure hx))
  have eq : total F A (fun x => C (b x) * sign (signed e D F x)) =ᵐ[μ]
      fun y => C (weight F A (signed e D F) b y) := by
    filter_upwards [Area.finite H l j k] with y p
    let : Fintype (preimages F A y) := p.fintype
    simp only [weight,Area.total,tsum_fintype,_root_.map_sum,map_smul,smul_eq_mul,mul_comm]
  exact ⟨q.congr eq,z.trans (integral_congr_ae eq)⟩

theorem integrable (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet A) (k : IsCompact (closure A))
    (h : Continuous b) : Integrable (weight F A (signed e D F) b) μ := by
  have re := ofRealCLM.integrable_comp (coordinate H l j m k h reCLM).1
  have im := ofRealCLM.integrable_comp (coordinate H l j m k h imCLM).1
  exact (re.add (im.mul_const I)).congr (ae_of_all _ fun _ => re_add_im _)

theorem density (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet A) (k : IsCompact (closure A))
    (h : Continuous b) (v : Continuous f) :
    (∫ y, f y • weight F A (signed e D F) b y ∂μ) =
      ∫ x in A, signed e D F x • f (F x) • b x ∂μ := by
  have w : Continuous (fun x => f (F x) • b x) := (v.comp l.continuous).smul h
  have t := ((signed_local H μ l).smul_continuous w).integrableOn_isCompact k |>.mono_set subset_closure
  have eq : (fun y => f y • weight F A (signed e D F) b y) =ᵐ[μ]
      weight F A (signed e D F) (fun x => f (F x) • b x) := by
    filter_upwards [Area.finite H l j k] with y p
    let : Fintype (preimages F A y) := p.fintype
    simp only [weight,Area.total,tsum_fintype,Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [show F x.val = y from x.property.2,smul_comm]
  rw [integral_congr_ae eq]
  have z (C : ℂ →L[ℝ] ℝ) :
      C (∫ y, weight F A (signed e D F) (fun x => f (F x) • b x) y ∂μ) =
        C (∫ x in A, signed e D F x • f (F x) • b x ∂μ) := by
    rw [← C.integral_comp_comm (integrable H l j m k w),← C.integral_comp_comm t,
      ← (coordinate H l j m k w C).2]
    simp only [map_smul,smul_eq_mul,mul_comm]
  exact Complex.ext (z reCLM) (z imCLM)

end QINilpotent.PaperII.PowerSum
