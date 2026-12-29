module

public import QINilpotent.PaperII.ChartPolynomial.Algebra
public import QINilpotent.PaperII.Admissible.Law

/-! Conversion between ordinary polynomials of specified order in §2
and polynomial maps with arbitrary finite-dimensional target. -/
@[expose] public section
namespace QINilpotent.PaperII.ChartPolynomial
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [FiniteDimensional ℝ V]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {x : G} {v : V} {p q : G → E} {r : G → ℝ} {a : G → Z}

omit [FiniteDimensional ℝ L] in
theorem of_order {n : ℕ} {a : L → ℂ} (h : Poly n a) : PolynomialMap a := by
  induction h with
  | zero | const => exact .const _
  | add _ _ u v => exact .add u v
  | mul l _ u => exact .factor l u

omit [FiniteDimensional ℝ L] in
theorem order {a : L → ℂ} (h : PolynomialMap a) : ∃ n, Poly (n+1) a := by
  induction h with
  | const a => exact ⟨0,.const 0 a⟩
  | add _ _ u v =>
    obtain ⟨j,r⟩ := u
    obtain ⟨k,s⟩ := v
    exact ⟨max j k,.add (r.mono (by omega)) (s.mono (by omega))⟩
  | factor l _ u =>
    obtain ⟨n,k⟩ := u
    exact ⟨n+1,.mul l k⟩

omit [IsTopologicalGroup G] in
theorem IsPoly.smooth (h : IsPoly e p) : Weak.smooth e p := PolynomialMap.smooth h

omit [IsTopologicalGroup G] in
theorem IsPoly.continuous (h : IsPoly e p) : Continuous p := h.smooth.continuous

omit [FiniteDimensional ℝ V] in
theorem IsPoly.local (H : Stratified e D i c) [IsIsometricSMul G G] [LocallyCompactSpace G]
    (h : IsPoly e p) : LocallyLipschitz p :=
  local_smooth H h.smooth

omit [FiniteDimensional ℝ V] in
theorem IsPoly.ae_ne (H : Stratified e D i c) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] (h : IsPoly e p) (k : IsPoly e q) (n : p ≠ q) :
    ∀ᵐ y ∂μ, p y ≠ q y := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  obtain ⟨x,nx⟩ := Function.ne_iff.mp n
  let f := fun y => p (e.exp y) - q (e.exp y)
  have a : PolynomialMap f := h.sub k
  have z : f (e.exp.symm x) ≠ 0 := by simp [f,nx,sub_ne_zero]
  have v := nonzero (μ.map e.exp.symm) a.analytic z
  simpa only [f,e.exp.apply_symm_apply,sub_ne_zero] using e.exp.symm.measurableEmbedding.ae_map_iff.mp v

end QINilpotent.PaperII.ChartPolynomial
