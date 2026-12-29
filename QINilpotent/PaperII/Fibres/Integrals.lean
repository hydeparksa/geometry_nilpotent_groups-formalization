module

public import QINilpotent.PaperII.Fibres.Collar

/-! Local integrability of the signed density and of a horizontal
differential evaluated on a locally bounded field. -/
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

theorem signed_local (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hf : LocallyLipschitz F) : LocallyIntegrable (signed e D F) μ :=
  ((H.pansu_field μ hf).postcomp ContinuousLinearMap.continuous_det).integrable

omit [SecondCountableTopology G] in
theorem field_local (H : Stratified e D i c) (h : LocalField μ Y) (hg : LocallyLipschitz g) :
    LocallyIntegrable (fun x => Admissible.diff e i g x (Y x)) μ := by
  let b := finBasis ℝ V
  have eq (x) : Admissible.diff e i g x (Y x) = ∑ j, b.coord j (Y x) *
      Stratified.slope e (i (b j)) g x := by
    conv_lhs => rw [← b.sum_repr (Y x),_root_.map_sum]
    simp only [map_smul,b,smul_eq_mul,diff_basis,Basis.coord_apply]
  simp_rw [eq]
  refine locallyIntegrable_finsetSum _ fun j _ => ?_
  exact (((component h j).pair (slope_field H μ hg (b j))).postcomp
    (P := fun z => z.1*z.2) (by fun_prop)).integrable

theorem Window.local_test (w : Window F U W) (h : Law H μ F s)
    (φ : Test e W) (hg : LocallyLipschitz g) (v : V) :
    (∫ x in s ∩ U, Admissible.diff e i (fun y => g y * φ.val (F y)) x
      (H.cofactorField F v x) ∂μ) = 0 := by
  let a := fun y => g y * φ.val (F y)
  have t := w.cut φ (local_smooth H (test_smooth φ)) h.lip hg
  rw [inter_comm,← Measure.restrict_restrict w.source.measurableSet,
    ← integral_indicator w.source.measurableSet]
  refine Eq.trans ?_ (h.test v t.1 t.2)
  apply integral_congr_ae
  filter_upwards with x
  by_cases m : x ∈ U
  · rw [indicator_of_mem m,diff_congr e i (inside (g := a) w.source m)]
  rw [indicator_of_notMem m,diff_out e i (w.outside h.lip.continuous φ g m),
    LinearMap.zero_apply]

end QINilpotent.PaperII.Fibres
