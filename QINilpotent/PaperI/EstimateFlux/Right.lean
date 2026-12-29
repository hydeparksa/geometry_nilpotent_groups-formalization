module

public import QINilpotent.PaperI.EstimateFlux.First
public import QINilpotent.PaperI.EstimateFlux.Affine
public import QINilpotent.PaperII.Average.Adjoint

/-! Reflection in logarithmic coordinates gives the right-hand version
of the divergence identity. Here diff denotes the signed right derivative
of Paper II, so reversing the sign of each primitive gives the usual
right derivative convention. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

open OrthogonalAction

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν] {φ : Kernel e} {m : ℕ}

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem reflect_value (φ : Kernel e) (x : L) : value (reflect φ) x = value φ (-x) := by
  simp only [value,reflect_val,exp_neg]

theorem reflect_moment (φ : Kernel e) (ν : Measure L) [IsAddHaarMeasure ν] (p : L → ℂ) :
    (∫ x, value (reflect φ) x • p x ∂ν) = ∫ x, value φ x • p (-x) ∂ν := by
  rw [← integral_neg_eq_self (fun x => value (reflect φ) x • p x) ν]
  simp only [reflect_value,neg_neg]

theorem Cancels.reflect (h : Cancels ν m φ) : Cancels ν m (OrthogonalAction.reflect φ) := by
  intro p hp
  rw [reflect_moment]
  apply h
  simpa only [zero_add,LinearMap.neg_apply,LinearMap.id_apply] using
    affine_poly hp 0 (-(LinearMap.id : L →ₗ[ℝ] L))

theorem reflect_mass (φ : Kernel e) (ν : Measure L) [IsAddHaarMeasure ν] :
    mass ν (reflect φ) = mass ν φ := by
  simp only [mass,reflect_value,integral_neg_eq_self]

variable (H : Stratified e δ i c)

theorem FirstZero.reflect (h : FirstZero ν H φ) : FirstZero ν H (OrthogonalAction.reflect φ) := by
  intro l
  let p := generatorCoord H l
  change (∫ x, value (OrthogonalAction.reflect φ) x • p x ∂ν) = 0
  rw [reflect_moment]
  simp only [map_neg,smul_neg,integral_neg,neg_eq_zero]
  exact h l

variable {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem reflect_divergence {f : ι → Kernel e}
    (eq : ∑ j, testField (stratifiedLaw H) univ (i (v j)) (f j) = reflect φ) :
    ∑ j, diff (stratifiedLaw H) (i (v j)) (reflect (f j)) = φ := by
  simp only [diff,LinearMap.comp_apply,reflect_twice,← _root_.map_sum,eq]

theorem Cancels.right (h : Cancels ν (c*(m-1)+1+1) φ) :
    ∃ f : ι → Kernel e, (∀ j, Cancels ν m (f j)) ∧
      ∑ j, diff (stratifiedLaw H) (i (v j)) (f j) = φ := by
  obtain ⟨f,hf,eq⟩ := h.reflect.left v H
  exact ⟨fun j => OrthogonalAction.reflect (f j),fun j => (hf j).reflect,
    reflect_divergence H v eq⟩

theorem FirstZero.right (h : FirstZero ν H φ) (hm : mass ν φ = 0) :
    ∃ f : ι → Kernel e, (∀ j, mass ν (f j) = 0) ∧
      ∑ j, diff (stratifiedLaw H) (i (v j)) (f j) = φ := by
  obtain ⟨f,hf,eq⟩ := (h.reflect H).left H v ((reflect_mass _ ν).trans hm)
  exact ⟨fun j => OrthogonalAction.reflect (f j),fun j => (reflect_mass _ ν).trans (hf j),
    reflect_divergence H v eq⟩

end QINilpotent.PaperI.Estimates
