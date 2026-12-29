module

public import QINilpotent.PaperII.Gradient.Transfer

/-! Test matrix coefficients of the action. Their weak derivatives are
the coefficients of the corresponding infinitesimal action. This
requires just one derivative of each input vector. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

noncomputable def matrixCoeff (z : E) : E →ₗ[ℝ] C(G,ℝ) where
  toFun u := ⟨fun g => ⟪z,ρ.act g u⟫,continuous_const.inner (ρ.cont u)⟩
  map_add' u w := by ext g; simp [inner_add_right]
  map_smul' t u := by ext g; simp [real_inner_smul_right]

noncomputable def coeff (e : ExpChart G L) (z : E) : E →ₗ[ℝ] Functional e univ :=
  (regular μ e univ).comp (ρ.matrixCoeff z)

theorem coeff_apply [CompleteSpace E] (z u : E) (φ : Kernel e) :
    ρ.coeff μ e z u φ = (⟪z,ρ.average μ φ u⟫ : ℂ) := by
  rw [inner_avg]
  rfl

variable [IsTopologicalGroup G] [IsMulRightInvariant μ]

theorem coeff_deriv (law : smoothLaw e) {u w : E} {v : L}
    (h : ρ.OrbitDeriv e v u w) (z : E) :
    weakField law univ v (ρ.coeff μ e z u) = ρ.coeff μ e z w := by
  apply regular_derivative μ law v (f := ρ.matrixCoeff z u) (g := ρ.matrixCoeff z w)
  intro x t
  have der := (ρ.act x).hasFDerivAt.comp_hasDerivAt t (h.at_time t)
  have d := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t der
  simpa only [matrixCoeff,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,
    ρ.mul,Function.comp_def,innerSL_apply_apply] using! d

end OrthogonalAction

namespace Projected
open FiniteType OrthogonalAction

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : τ → κ × ι → ℝ)
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    (v : Basis ι ℝ V)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthogonalAction G E) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] [IsMulRightInvariant μ]
    {u : κ → E} {du : κ × ι → E}

def Derivatives (u : κ → E) (du : κ × ι → E) : Prop :=
  ∀ p : κ × ι, ρ.OrbitDeriv e (i (v p.2)) (u p.1) (du p)

omit [Fintype τ] [FiniteDimensional ℝ L] in
theorem scaled_row (h : Derivatives (e := e) (i := i) v ρ u du)
    {r : ℝ} (hr : 0 < r) (z : E) (b : τ) :
    let F := (ρ.scale D hr).coeff μ e z
    evaluate (letters H v) (fun a => F (u a)) (row A b) =
      F (r • apply A du b) := by
  let F := (ρ.scale D hr).coeff μ e z
  have eq (p : κ × ι) : letters H v p.2 (F (u p.1)) = F (r • du p) :=
    (ρ.scale D hr).coeff_deriv μ (stratifiedLaw H) ((h p).scale H hr) z
  dsimp only
  rw [evaluate_row,apply,apply,Finset.smul_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [smul_comm r,map_smul]
  exact congrArg (fun y => A b p • y) (eq p)

variable [CompleteSpace E]

omit [Fintype τ] [FiniteDimensional ℝ L] in
theorem scaled_equations (h : Derivatives (e := e) (i := i) v ρ u du)
    {r : ℝ} (hr : 0 < r) (z : E) :
    let F := (ρ.scale D hr).coeff μ e z
    Equations A H v (fun a => F (u a))
      (fun b => Complex.reLm.comp (F (r • apply A du b))) := by
  intro F b φ
  rw [scaled_row A H v ρ μ h hr z]
  simp only [F,coeff_apply,LinearMap.comp_apply]
  rfl

end Projected
end QINilpotent.PaperII
