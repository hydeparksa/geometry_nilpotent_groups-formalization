module

public import QINilpotent.PaperII.PowerSum.Slice

/-! Spanning horizontal directions suffice to make a signed
density constant on a connected target window. We only need
the equality against compactly supported tests. -/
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
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K A : Set G} {r : G → ℝ} {M : ℝ}
    {S : Set V}
open Complex

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsHaarMeasure μ] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem test_int (a : Integrable f μ) (φ : Test e W) :
    Integrable (fun y => φ.val y * f y) μ := by
  obtain ⟨C,c⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  exact a.bdd_mul (test_cont φ).aestronglyMeasurable (ae_of_all _ c)

noncomputable def distribution (e : ExpChart G L) (W : Set G)
    (a : Integrable f μ) : Functional e W where
  toFun φ := ((∫ y, φ.val y * f y ∂μ : ℝ) : ℂ)
  map_add' φ ψ := by
    change ((∫ y, (φ.val y + ψ.val y) * f y ∂μ : ℝ) : ℂ) = _
    simp only [add_mul,integral_add (test_int a φ) (test_int a ψ),ofReal_add]
  map_smul' t φ := by
    change ((∫ y, (t * φ.val y) * f y ∂μ : ℝ) : ℂ) = _
    simp only [mul_assoc,integral_const_mul,ofReal_mul,real_smul]
    rfl

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] in
theorem test_const (H : Stratified e D i c) (a : Integrable f μ) (o : IsOpen W)
    (b : IsConnected W) (p : Submodule.span ℝ S = ⊤)
    (z : ∀ v ∈ S, ∀ φ : Test e W, (∫ y, field e (i v) φ.val y • (f y : ℂ) ∂μ) = 0) :
    ∃ t : ℝ, ∀ φ : Test e W, (∫ y, φ.val y * f y ∂μ) = ∫ y, φ.val y * t ∂μ := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  let M := distribution e W a
  let D' := Weak.horizontal (stratifiedLaw H) W i
  have d : ∀ v ∈ S, D' v M = 0 := by
    intro v hv
    apply LinearMap.ext
    intro φ
    change -((∫ y, field e (i v) φ.val y * f y ∂μ : ℝ) : ℂ) = 0
    simpa only [real_smul,← ofReal_mul,integral_complex_ofReal,neg_eq_zero] using z v hv φ
  have k : killed D' 1 M := by
    refine killed.of_step fun v => ?_
    have t : v ∈ Submodule.span ℝ S := by rw [p]; exact Submodule.mem_top
    have q : D' v M = 0 := by
      induction t using Submodule.span_induction with
      | mem x hx => exact d x hx
      | zero => rw [map_zero,LinearMap.zero_apply]
      | add x y _ _ u w => rw [map_add,LinearMap.add_apply,u,w,add_zero]
      | smul r x _ u => rw [map_smul,LinearMap.smul_apply,u,smul_zero]
    rw [q]
    exact .zero _ _
  have j := ordinary_bound H k
  obtain ⟨t,l⟩ := constant_of_weakOrd (μ.map e.exp.symm) o b (fun v => (j.step v).eq_zero)
  refine ⟨t.re,fun φ => ?_⟩
  rw [integral_chart μ e (fun y => φ.val y * t.re)]
  have g := congrArg Complex.re (l.2 φ)
  rw [integral_smul_const] at g
  simpa only [M,distribution,LinearMap.coe_mk,AddHom.coe_mk,ofReal_re,value,smul_re,
    integral_mul_const,smul_eq_mul] using g

theorem of_span (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s) (p : Submodule.span ℝ S = ⊤)
    (h : ∀ ⦃U W⦄, Window F U W → ∀ v ∈ S, ∀ φ : Test e W,
      (∫ y, field e (i v) φ.val y • (Area.count F (signed e D F) (s ∩ U) y : ℂ) ∂μ) = 0) :
    Law H μ F s := by
  apply Jumps.divergence H l j m
  intro U W w
  have b := m.inter w.source.measurableSet
  have k := compact w s
  obtain ⟨t,a⟩ := test_const H (Area.count_integrable H l j b k) w.target w.connected p (h w)
  refine ⟨t,Counts.of_tests (e := e) l.continuous.measurable w.target ?_ ?_⟩
  · intro φ
    exact (((signed_local H μ l).indicator m).continuous_mul
      ((test_cont φ).comp l.continuous)).integrableOn_isCompact w.compact |>.mono_set subset_closure
  intro φ
  obtain ⟨M,q⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  have z := (Area.density H l j b k (test_cont φ).measurable (M := M)
    (fun _ _ => q _)).trans (a φ)
  rw [← restrict_restrict m,← integral_indicator m] at z
  simpa only [indicator_mul_right] using z

end QINilpotent.PaperII.PowerSum
