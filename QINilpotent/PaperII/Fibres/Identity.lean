module

public import QINilpotent.PaperII.Fibres.Integrals

/-! The two identities on a target neighbourhood. The determinant
keeps its sign. The first equation is scalar and the second applies
separately to each coordinate of the Lipschitz map. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}

theorem Window.parts (w : Window F U W) (h : Law H μ F s)
    (φ : Test e W) (hg : LocallyLipschitz g) (v : V) :
    (∫ x in s ∩ U, φ.val (F x) * Admissible.diff e i g x (H.cofactorField F v x) ∂μ) =
      -(∫ x in s ∩ U, field e (i v) φ.val (F x) * (g x * signed e D F x) ∂μ) := by
  have l := (local_smooth H (test_smooth φ)).comp h.lip
  have cf := h.lip.continuous
  have a := (field_local H (H.cofactor_field μ h.lip v) hg).continuous_mul
    ((test_cont φ).comp cf)
  have hc : Continuous (fun x => field e (i v) φ.val (F x)) :=
    ((test_smooth φ).field (stratifiedLaw H) _).continuous.comp cf
  have b := ((signed_local H μ h.lip).continuous_mul hg.continuous).continuous_mul hc
  simp only [Function.comp_apply] at a
  rw [← add_eq_zero_iff_eq_neg,← integral_add (restrict_int w.compact s a) (restrict_int w.compact s b)]
  refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_)) (w.local_test h φ hg v)
  filter_upwards [diff_mul H μ hg l,H.ae_pansu μ h.lip] with x p d
  simp only [Function.comp_apply] at p
  rw [p,diff_pansu H h.lip d (test_smooth φ)]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    H.block_cofactor h.lip,map_smul,smul_eq_mul,field,ContinuousLinearMap.coe_coe]
  ring

theorem Window.constant (w : Window F U W) (h : Law H μ F s)
    (φ : Test e W) (v : V) :
    (∫ x in s ∩ U, field e (i v) φ.val (F x) * signed e D F x ∂μ) = 0 := by
  have l : LocallyLipschitz (fun _ : G => (1:ℝ)) :=
    (LipschitzWith.const 1).locallyLipschitz
  have z (x : G) : Admissible.diff e i (fun _ : G => (1:ℝ)) x = 0 := by
    exact diff_at fun v => hasDerivAt_const _ _
  simpa only [z,LinearMap.zero_apply,mul_zero,integral_zero,one_mul,eq_neg_iff_add_eq_zero,
    zero_add] using w.parts h φ l v

end QINilpotent.PaperII.Fibres
