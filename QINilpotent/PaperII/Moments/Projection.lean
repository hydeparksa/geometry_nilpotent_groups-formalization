module

public import QINilpotent.PaperII.Moments.Equation
public import QINilpotent.PaperII.Gradient.System

/-! Project the horizontal equation off the parameter space.
The unknown parameter disappears before taking the signed first
moment. This works also when the parameter space is zero. -/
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

noncomputable def project (A : κ × ι → ℝ) : (V →ₗ[ℝ] E) →ₗ[ℝ] ℝ :=
  ∑ j : κ × ι, A j • (w.coord j.1).comp (LinearMap.applyₗ (v j.2))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem project_apply (A : κ × ι → ℝ) (T : V →ₗ[ℝ] E) :
    project v w A T = ∑ j, A j * w.coord j.1 (T (v j.2)) := by
  rw [project,LinearMap.sum_apply]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem project_zero (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (j : κ × ι) (z : Z) :
    project v w (projection (matrices v w X) j) (X z) = 0 := by
  have t := (Projected.projection_zero (matrices v w X) (entries v w (X z)).ofLp).mpr ⟨z,rfl⟩
  rw [project_apply]
  exact congrFun t j

noncomputable def integrand (H : Stratified e D i c) (F : G → G) (g : G → E) (φ : Test e W)
    (j : κ × ι) (x : G) :=
  φ.val (F x) * Admissible.diff e i (fun x => w.coord j.1 (g x)) x
    (H.cofactorField F (v j.2) x)

omit [Fintype κ] [Fintype ι] in
theorem Equation.int (h : Equation H μ F s X R g u) (b : Window F U W)
    (φ : Test e W) (j : κ × ι) :
    Integrable (integrand v w H F g φ j) (μ.restrict (s ∩ U)) := by
  have r := field_local H (H.cofactor_field μ h.law.lip (v j.2)) (lip_coord w h.lip j.1)
  exact restrict_int b.compact s
    (r.continuous_mul ((test_cont φ).comp h.law.lip.continuous))

theorem Equation.integrand_sum (h : Equation H μ F s X R g u) (φ : Test e W)
    {A : κ × ι → ℝ} (z : ∀ t, project v w A (X t) = 0) :
    ∀ᵐ x ∂μ, x ∈ s → ∑ j, A j * integrand v w H F g φ j x =
      φ.val (F x) * (project v w A (R (F x)) * signed e D F x) := by
  filter_upwards [h.cofactor w] with x a m
  have p : project v w A (R (F x)) = project v w A (X (u x) + R (F x)) := by
    rw [map_add,z,zero_add]
  rw [p,project_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integrand,a m]
  ring

end QINilpotent.PaperII.Moments
