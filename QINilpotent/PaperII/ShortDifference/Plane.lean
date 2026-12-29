module

public import QINilpotent.PaperII.ShortDifference.Entire
public import QINilpotent.PaperII.PlaneCR.Uniqueness

/-! Polynomiality in terms of finite differences. Each tuple of translation parameters may have its own exceptional null set. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Graph Stratified PlaneCR
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}

noncomputable def traceOn (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (m : G → ℂ) (y : G) : ℂ → ℂ := fun z => m (Graph.sheet e i T y z)

def PlanePoly (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (n : ℕ) (m : G → ℂ) := ∀ u z, ∀ᵐ y ∂μ, step u n (traceOn e i T m y) z = 0

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem sheet_ae {p : G → Prop} (h : ∀ᵐ x ∂μ, p x) (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (T : ℂ →L[ℝ] V) (z : ℂ) : ∀ᵐ x ∂μ, p (Graph.sheet e i T x z) :=
  (quasiMeasurePreserving_mul_right μ _).ae h

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem PlanePoly.congr (b : PlanePoly μ e i T n m) (t : m =ᵐ[μ] r) : PlanePoly μ e i T n r := by
  intro u z
  filter_upwards [b u z,ae_all_iff.mpr (fun k : ℕ => sheet_ae t e i T (z+k • u))] with x h q
  exact (step_congr (fun k _ => (q k).symm)).trans h

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [SecondCountableTopology G] [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G]
    [IsHaarMeasure μ] in
theorem PlanePoly.zero (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (T : ℂ →L[ℝ] V) (n : ℕ) : PlanePoly μ e i T n 0 :=
  fun _ _ => ae_of_all _ fun _ => step_vanish fun _ _ => rfl

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [SecondCountableTopology G] in
theorem trace_local (H : Stratified e D i c) (l : LocallyIntegrable m μ) (T : ℂ →L[ℝ] V)
    (u z : ℂ) (n : ℕ) : LocallyIntegrable (fun y => step u n (traceOn e i T m y) z) μ := by
  induction n generalizing z with
  | zero =>
    let : MeasurableSpace L := borel L
    have : BorelSpace L := ⟨rfl⟩
    have := haar_right e D μ H.smooth
    apply locallyIntegrable_iff.mpr
    intro K cp
    let a := Homeomorph.mulRight (e.exp (i (T z)))
    have q := (measurePreserving_mul_right μ (e.exp (i (T z)))).integrableOn_comp_preimage
      (f := m) (s := a '' K) a.measurableEmbedding
    exact (q.mpr (l.integrableOn_isCompact (cp.image a.continuous))).mono_set (subset_preimage_image _ _)
  | succ n ih =>
    simp only [step_succ]
    exact (ih (z+u)).sub (ih z)

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [SecondCountableTopology G] in
theorem trace_pair (H : Stratified e D i c) (l : LocallyIntegrable m μ) (T : ℂ →L[ℝ] V)
    (u z : ℂ) (n : ℕ) (φ : Kernel e) :
    step u n (pair μ e i T φ.val m) z =
      ∫ x, φ.val x • step u n (traceOn e i T m x) z ∂μ := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have t (w : ℂ) := (trace_local H l T u w n).integrable_smul_left_of_hasCompactSupport
      (test_cont φ) (test_compact φ)
    simp only [step_succ,ih,smul_sub]
    rw [integral_sub (t _) (t _)]

end QINilpotent.PaperII.Short
