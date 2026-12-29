module

public import QINilpotent.PaperI.WordRates.Compact

/-! Compact estimates persist under polynomial changes of coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I U V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem stationary_bound {b : Ω → U} (h : PolyMoments μ b) (r : I → ℝ) :
    Growth μ r 0 (fun _ => b) := by
  intro l
  have g := h.linear l
  refine ⟨fun _ => g.all,_,⟨fun _ => lpNorm_nonneg,g.cost⟩,fun i R _ _ p _ _ => ?_⟩
  simp only [Real.rpow_zero,mul_one,le_refl]

variable [IsProbabilityMeasure μ]
omit [FiniteDimensional ℝ U]

theorem uniform_polynomial {x : I → Ω → U} {r : I → ℝ} (h : Growth μ r 0 x)
    {A : U → V} (k : PolynomialMap A) : Growth μ r 0 (fun i ω => A (x i ω)) := by
  induction k with
  | const v =>
    intro l
    exact stationary_bound (PolyMoments.const (l v) (μ := μ)) r LinearMap.id
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | factor c _ j =>
    have t := (h.linear c).bilinear j (LinearMap.lsmul ℝ V)
    simpa only [zero_add,LinearMap.lsmul_apply] using t

theorem OnCompacts.poly [TopologicalSpace I] {x : I → Ω → U} (h : OnCompacts μ x)
    {A : U → V} (k : PolynomialMap A) : OnCompacts μ (fun i ω => A (x i ω)) :=
  fun _ hB => uniform_polynomial (h _ hB) k

end QINilpotent.PaperI.Geometry
