module

public import QINilpotent.PaperII.SymbolTestField.Closed

/-! The smoothing theorem with a fixed coefficient and a compactly supported
multiplier. At and below the source degree one can take ordinary limits. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G → G} {τ : Form L n} {φ : Mollifier e vol} {σ : fullGroup H.horizontal}

noncomputable def sample (C : Chain L n) (τ : Form L n) (b : Kernel e)
    (z : G × G × (L →L[ℝ] L)) :=
  b.val z.1 * C (τ.compContinuousLinearMap z.2.2)

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
theorem sample_weight (d : chainWeight e D j C) (h : formWeight e D q τ) (b : Kernel e) :
    pullbackWeight e D j q (sample C τ b) := by
  intro r hr A T ht x y
  have t := d r hr (τ.compContinuousLinearMap A)
  rw [h.scale hr ht,map_smul] at t
  change r^j • (b.val x * C (τ.compContinuousLinearMap A)) =
    r^q • (b.val x * C (τ.compContinuousLinearMap T))
  rw [← mul_smul_comm,← mul_smul_comm,t]

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem sample_cont (C : Chain L n) (τ : Form L n) (b : Kernel e) :
    Continuous (sample C τ b) := by
  have p : Continuous (fun A : L →L[ℝ] L => τ.compContinuousLinearMap A) :=
    (smooth_pull (contDiff_const (c := τ)) contDiff_id).continuous
  exact ((test_cont b).comp continuous_fst).mul
    ((C.continuous.comp p).comp (continuous_snd.comp continuous_snd))

omit [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V] in
theorem drop_low (H : Stratified e D i c) (hf : LocallyLipschitz F)
    (d : chainWeight e D j C) (h : formWeight e D q τ) (b : Kernel e) (l : j ≠ q) (x : G) :
    gradedValue e D (sample C τ b) F x = 0 :=
  (sample_weight d h b).zero l (fun v => (H.pansu_graded hf x (r := 2)
    (by norm_num) v).symm) x (F x)

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsHaarMeasure vol] [BorelSpace G] in
theorem sample_integral (C : Chain L n) (τ : Form L n) (b : Kernel e)
    (P : G → L →L[ℝ] L) (F : G → G) :
    (∫ x in tsupport b.val, sample C τ b (x,F x,P x) ∂vol) =
      ∫ x, b.val x * C (τ.compContinuousLinearMap (P x)) ∂vol := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [sample,image_eq_zero_of_notMem_tsupport hx,zero_mul]

end SymbolTest

end QINilpotent.PaperII
