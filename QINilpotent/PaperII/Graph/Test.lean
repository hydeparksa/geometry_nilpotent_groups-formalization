module

public import QINilpotent.PaperII.Graph.Fubini

/-! To test all leaves at once multiply the ambient test by
a bump of integral one in the parameter space. The integral of the
term differentiating this bump vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] V}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsAddHaarMeasure ν] {β : E → ℝ} {a : G → ℝ}

noncomputable def testTerm (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : E →L[ℝ] V)
    (β : E → ℝ) (φ : Kernel e) (t : E) (a : G → ℝ) (z : G × E) :=
  fderiv ℝ (β * (φ.val ∘ sheet e i T z.1)) z.2 t * a (sheet e i T z.1 z.2)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem test_int (ha : LocalField μ a) (φ : Kernel e) :
    Integrable (fun x => φ.val x * a x) μ :=
  ha.integrable.integrable_smul_left_of_hasCompactSupport (test_cont φ) (test_compact φ)

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem field_int (law : smoothLaw e) (ha : LocalField μ a) (φ : Kernel e) (v : L) :
    Integrable (fun x => Weak.field e v φ.val x * a x) μ := by
  simpa only [testField_val] using test_int ha (testField law univ v φ)

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] in
theorem Flat.transfer [IsMulRightInvariant μ] (p : Flat e i T) (law : smoothLaw e)
    (ha : LocalField μ a) (hc : ContDiff ℝ ∞ β) (hs : HasCompactSupport β)
    (hb : ∫ t, β t ∂ν = 1) (φ : Kernel e) (t : E) :
    Integrable (testTerm e i T β φ t a) (μ.prod ν) ∧
    (∫ z, testTerm e i T β φ t a z ∂μ.prod ν) = ∫ x, Weak.field e (i (T t)) φ.val x * a x ∂μ := by
  have int := translate_prod e i T (hc.continuous.integrable_of_hasCompactSupport hs (μ := ν))
    (field_int law ha φ (i (T t)))
  have rem := translate_prod e i T (test_integrable (μ := ν) hc hs t) (test_int ha φ)
  have z : ∫ s, fderiv ℝ β s t ∂ν = 0 := by
    simpa using (parts (μ := ν) (show LipschitzWith 0 (fun _ : E => (1:ℝ)) from
      LipschitzWith.of_dist_le_mul fun _ _ => by simp) hc hs (-t)).symm
  have eq : testTerm e i T β φ t a =
      fun z => β z.2 * (Weak.field e (i (T t)) φ.val (sheet e i T z.1 z.2) * a (sheet e i T z.1 z.2)) +
        fderiv ℝ β z.2 t * (φ.val (sheet e i T z.1 z.2) * a (sheet e i T z.1 z.2)) := by
    funext y
    rw [testTerm,fderiv_mul (hc.differentiable (by simp) _)
      ((sheet_smooth law (test_smooth φ) T y.1).differentiable (by simp) _)]
    simp [p.field law (test_smooth φ)]
    ring
  rw [eq,integral_add int.1 rem.1,int.2,rem.2,z,hb,one_mul,zero_mul,add_zero]
  exact ⟨int.1.add rem.1,rfl⟩

omit [IsIsometricSMul G G] in
theorem Flat.transfer_eq (p : Flat e i T) (H : Stratified e D i c) {b : G → ℝ}
    (ha : LocalField μ a) (hb : LocalField μ b) (s t : E)
    (h : ∀ᵐ x ∂μ, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ r, fderiv ℝ ψ r s * a (sheet e i T x r) -
        fderiv ℝ ψ r t * b (sheet e i T x r) ∂ν) = 0)
    (φ : Kernel e) :
    (∫ x, Weak.field e (i (T s)) φ.val x * a x ∂μ) =
      ∫ x, Weak.field e (i (T t)) φ.val x * b x ∂μ := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  let u := bump E 0
  have sm : ContDiff ℝ ∞ (u.normed ν) := u.contDiff_normed
  have cp := u.hasCompactSupport_normed (μ := ν)
  have f := p.transfer H.smooth ha sm cp u.integral_normed φ s
  have g := p.transfer H.smooth hb sm cp u.integral_normed φ t
  rw [← f.2,← g.2,← sub_eq_zero,← integral_sub f.1 g.1]
  refine Eq.trans (integral_prod _ (f.1.sub g.1)) ?_
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx using
    hx _ (sm.mul (sheet_smooth H.smooth (test_smooth φ) T x)) cp.mul_right

end QINilpotent.PaperII.Graph
