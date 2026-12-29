module

public import QINilpotent.PaperII.Moments.Projection

/-! Each projected row of the signed first moment is represented
by the corresponding polynomial row multiplied by the zeroth density. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open Projected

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
    {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Basis ι ℝ V) (w : Basis κ ℝ E)

noncomputable def components (d : Data H μ F s U W) (l : LocallyLipschitz g) (j : κ) :=
  d.moment (lip_coord w l j).continuous

noncomputable def columns (H : Stratified e D i c) (W : Set G) (j : ι) :=
  Weak.horizontal (stratifiedLaw H) W i (v j)

theorem Equation.evaluate (h : Equation H μ F s X R g u) (d : Data H μ F s U W)
    (A : κ × ι → κ × ι → ℝ) (j : κ × ι)
    (z : ∀ t, project v w (A j) (X t) = 0) (φ : Test e W) :
    FiniteType.evaluate (columns v H W) (components w d h.lip) (row A j) φ =
      ((∫ x in s ∩ U, φ.val (F x) * (project v w (A j) (R (F x)) * signed e D F x) ∂μ : ℝ) : ℂ) := by
  have eq : (fun x => φ.val (F x) * (project v w (A j) (R (F x)) * signed e D F x)) =ᵐ[μ.restrict (s ∩ U)]
      fun x => ∑ a, A j a * integrand v w H F g φ a x := by
    filter_upwards [ae_restrict_of_ae (h.integrand_sum v w φ z),
      ae_restrict_mem (d.law.measurable.inter d.window.source.measurableSet)] with x k m using
      (k m.1).symm
  rw [integral_congr_ae eq,integral_finsetSum _ (fun a _ => (h.int v w d.window φ a).const_mul (A j a)),
    Complex.ofReal_sum,evaluate_row,Projected.apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.smul_apply,columns,components,d.partial (lip_coord w h.lip _),
    integral_const_mul,Complex.ofReal_mul,Complex.real_smul]
  rfl

theorem Equation.row_density [MeasurableSpace L] [BorelSpace L]
    (h : Equation H μ F s X R g u) (z : Density d (fun _ => 1) (fun _ => a₀)) (j : κ × ι) :
    let A := projection (matrices v w X)
    let T := FiniteType.evaluate (columns v H W) (components w d h.lip) (row A j)
    ∃ p, PolynomialMap p ∧ Represents (μ.map e.exp.symm) T p := by
  intro A T
  let r := fun y => project v w (A j) (R y)
  have k : IsPoly e r := h.poly.map _
  let f := fun y => r y * a₀
  have p : IsPoly e f := k.smul (.const _ _)
  have q : PolynomialMap (fun x => (f (e.exp x) : ℂ)) :=
    PolynomialMap.map p Complex.ofRealCLM.toLinearMap
  refine ⟨_,q,q.smooth,fun φ => ?_⟩
  rw [show T = _ from rfl,h.evaluate v w d A j (project_zero v w X j),
    (z.times k.smooth) φ,integral_chart μ e]
  simp only [value,Complex.real_smul,← Complex.ofReal_mul,integral_complex_ofReal,f,r]

end QINilpotent.PaperII.Moments
