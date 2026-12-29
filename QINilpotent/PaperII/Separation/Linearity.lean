module

public import QINilpotent.PaperII.Moments.Conclusion

/-! For each test the divergence pairing is a linear form in
the target direction. Hence a spanning set suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.Separation
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}

theorem test_int (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hf : LocallyLipschitz F) (s : Set G) (φ : Kernel e) (y : V) :
    Integrable (fun x => gradient e φ.val x (i (H.cofactorField F y x))) (μ.restrict s) := by
  have t := (pairing H (H.cofactor_field μ hf y) (local_smooth H (test_smooth φ))
    (test_compact φ) le_rfl).1
  simp only [diff_smooth (stratifiedLaw H) i (test_smooth φ),
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe] at t
  exact t.restrict

noncomputable def flux (H : Stratified e D i c) (hf : LocallyLipschitz F)
    (n : Nonsingular e D μ F) (s : Set G) (φ : Kernel e) : V →ₗ[ℝ] ℝ where
  toFun y := ∫ x in s, gradient e φ.val x (i (H.cofactorField F y x)) ∂μ
  map_add' y z := by
    rw [← integral_add (test_int H μ hf s φ y) (test_int H μ hf s φ z)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae n] with x q
    simp only [H.cofactor_regular hf q,map_add,smul_add]
  map_smul' t y := by
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae n] with x q
    simp only [H.cofactor_regular hf q,map_smul,smul_comm (signed e D F x) t]

theorem flux_eq (H : Stratified e D i c) (hf : LocallyLipschitz F)
    (n : Nonsingular e D μ F) (ms : MeasurableSet s) (φ : Kernel e) (y : V) :
    flux H hf n s φ y =
      ∫ x, gradient e φ.val x (i (s.indicator (H.cofactorField F y) x)) ∂μ := by
  rw [flux,LinearMap.coe_mk,AddHom.coe_mk,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases m : x ∈ s <;> simp [m]

theorem law_of_span (H : Stratified e D i c) (hf : LocallyLipschitz F)
    (n : Nonsingular e D μ F) (ms : MeasurableSet s) {S : Set V}
    (b : Submodule.span ℝ S = ⊤)
    (h : ∀ y ∈ S, divFree μ e i (s.indicator (H.cofactorField F y))) :
    Law H μ F s := by
  refine ⟨hf,ms,fun y φ => ?_⟩
  rw [← flux_eq H hf n ms φ]
  have z : Submodule.span ℝ S ≤ (flux H hf n s φ).ker := by
    refine Submodule.span_le.mpr fun w m => LinearMap.mem_ker.mpr ?_
    rw [flux_eq H hf n ms φ]
    exact h w m φ
  rw [b] at z
  exact z (Submodule.mem_top (x := y))

end QINilpotent.PaperII.Separation
