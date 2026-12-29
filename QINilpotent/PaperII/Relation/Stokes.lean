module

public import QINilpotent.PaperII.Relation.Value

/-! The divergence identity for a horizontal relation, with the
test on each side and a complex coefficient. We integrate throughout
on the compact support of the source test. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

noncomputable def testValue (H : Stratified e D i c) (B : G ≃ G) (C : Form V 2 →L[ℝ] ℂ)
    (χ b : G → ℝ) (ζ : V →L[ℝ] ℝ) (x : G) :=
  value H C χ b ζ x (B x) (pansu e D B x)

theorem projected (H : Stratified e D i c) (hf : LipschitzWith k B) (h : IsRelation e i C)
    (hχ : smooth e χ) (hc : HasCompactSupport χ) (hb : smooth e b) (ζ : V →L[ℝ] ℝ)
    (p : ℂ →L[ℝ] ℝ) :
    IntegrableOn (fun x => p (testValue H B C χ b ζ x)) (tsupport χ) μ ∧
      (∫ x in tsupport χ, p (testValue H B C χ b ζ x) ∂μ) = 0 := by
  let z := p.comp (lift i C)
  let α := cov (hor H ζ)
  let P := piece H z α χ b 0
  have t : (fun x => p (testValue H B C χ b ζ x)) = gradedValue e D P B :=
    funext fun _ => value_proj _ _ _ _ _ _ _ _ _
  rw [t]
  have w := lift_weight H C p
  have a := hor_weight H ζ
  constructor
  · obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
    have cp : Continuous P := coefficient_cont H z α hχ hb _
    have wp : pullbackWeight e D 2 2 P := coefficient_weight H w a χ b 0
    obtain ⟨M,_,bd⟩ := φ.compact_bound H wp le_rfl cp hf.locallyLipschitz hc
    apply IntegrableOn.of_bound hc.measure_lt_top
      (Mollifier.graded_measurable H μ cp hf.locallyLipschitz).restrict M
    filter_upwards [ae_restrict_mem hc.measurableSet,
      ae_restrict_of_ae (H.ae_pansu μ hf.locallyLipschitz)] with x hx tx
    exact (bd x hx).2 tx
  · have cy : Cycle e z := fun α => (congrArg p (h α)).trans (map_zero p)
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) ?_)
      (divergence H μ cy (hor_closed H ζ) w a hf.locallyLipschitz hχ hc hb)
    exact fun x hx => coefficient_off e z α χ b _ _ hx _

theorem stokes (H : Stratified e D i c) (hf : LipschitzWith k B) (h : IsRelation e i C)
    (hχ : smooth e χ) (hc : HasCompactSupport χ) (hb : smooth e b) (ζ : V →L[ℝ] ℝ) :
    IntegrableOn (testValue H B C χ b ζ) (tsupport χ) μ ∧
      (∫ x in tsupport χ, testValue H B C χ b ζ x ∂μ) = 0 := by
  let f := testValue H B C χ b ζ
  have p := projected (μ := μ) H hf h hχ hc hb ζ
  have int : Integrable f (μ.restrict (tsupport χ)) := by
    have r := (p Complex.reCLM).1.ofReal (𝕜 := ℂ)
    have s := (p Complex.imCLM).1.ofReal (𝕜 := ℂ)
    exact (r.add (s.mul_const Complex.I)).congr (Eventually.of_forall fun x => Complex.re_add_im (f x))
  refine ⟨int,?_⟩
  have g (q : ℂ →L[ℝ] ℝ) : q (∫ x in tsupport χ, f x ∂μ) = 0 :=
    (q.integral_comp_comm int).symm.trans (p q).2
  exact Complex.ext (g Complex.reCLM) (g Complex.imCLM)

end QINilpotent.PaperII.Relation
