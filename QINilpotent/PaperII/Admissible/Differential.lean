module

public import QINilpotent.PaperII.Admissible.Regular
public import QINilpotent.PaperII.Cofactor.Chain

/-! The horizontal differential in a fixed frame. Along lines we work
with actual derivatives. All identities at points of differentiability
are independent of this choice of frame. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : G → E}

noncomputable def diff (e : ExpChart G L) (i : V →ₗ[ℝ] L) (u : G → E) (x : G) : V →ₗ[ℝ] E :=
  (finBasis ℝ V).constr ℝ fun j => Stratified.slope e (i (finBasis ℝ V j)) u x

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L]
    [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem diff_basis (e : ExpChart G L) (i : V →ₗ[ℝ] L) (u : G → E) (x : G) (j) :
    diff e i u x (finBasis ℝ V j) = Stratified.slope e (i (finBasis ℝ V j)) u x :=
  Basis.constr_basis ..

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L]
    [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem diff_at {A : V →ₗ[ℝ] E}
    (h : ∀ v, HasDerivAt (Stratified.along e (i v) u x) (A v) 0) : diff e i u x = A := by
  apply (finBasis ℝ V).ext
  intro j
  rw [diff_basis]
  exact (h _).deriv

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L]
    [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem diff_smooth (h : smoothLaw e) (i : V →ₗ[ℝ] L) (hu : Weak.smooth e u) (x : G) :
    diff e i u x = (gradient e u x).toLinearMap.comp i := by
  apply diff_at
  intro v
  simpa only [zero_smul,e.zero,mul_one] using! field_line h hu x (i v) 0

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L]
    [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem diff_congr (e : ExpChart G L) (i : V →ₗ[ℝ] L) (h : u =ᶠ[𝓝 x] w) :
    diff e i u x = diff e i w x := by
  apply (finBasis ℝ V).ext
  intro j
  let X := i (finBasis ℝ V j)
  have t : Tendsto (fun s : ℝ => x * e.exp (s • X)) (𝓝 0) (𝓝 x) := by
    simpa only [Pi.mul_apply,Function.comp_apply,id_eq,zero_smul,e.zero,mul_one] using!
      (continuous_const.mul (e.exp.continuous.comp
        (continuous_id.smul continuous_const)) : Continuous (fun s : ℝ => x * e.exp (s • X))).tendsto 0
  rw [diff_basis,diff_basis]
  exact (h.comp_tendsto t).deriv_eq

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L]
    [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem diff_out (e : ExpChart G L) (i : V →ₗ[ℝ] L) (h : x ∉ tsupport f) : diff e i f x = 0 := by
  apply (finBasis ℝ V).ext
  intro j
  rw [diff_basis,slope_out h,LinearMap.zero_apply]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [IsHaarMeasure μ] in
theorem diff_pansu (H : Stratified e D i c) (hf : LocallyLipschitz F) (h : pansuAt D F x)
    (hu : Weak.smooth e u) :
    diff e i (u ∘ F) x = (gradient e u (F x)).toLinearMap.comp (i.comp (H.pansuBlock F x)) :=
  diff_at (H.pansu_chain hf h hu)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem slope_field (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hu : LocallyLipschitz u) (v : V) : LocalField μ (Stratified.slope e (i v) u) := by
  refine ⟨(slope_measurable e (i v) hu.continuous).aestronglyMeasurable,fun s hs => ?_⟩
  obtain ⟨K,b⟩ := H.line_bound v hu hs
  exact ⟨K,fun y hy => norm_deriv_le_of_lipschitzOn (closedBall_mem_nhds _ zero_lt_one) (b y hy)⟩

end QINilpotent.PaperII.Admissible
