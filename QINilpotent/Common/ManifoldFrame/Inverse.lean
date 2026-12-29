module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import QINilpotent.Common.ManifoldFrame.Logarithm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A local inverse with smoothness and inverse laws on neighbourhoods. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E]

theorem inverse_germ {f : E → E} {x : E} {A : E ≃L[ℝ] E}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (a : HasFDerivAt f (A : E →L[ℝ] E) x) :
    ∃ r : E → E, r (f x) = x ∧ HasFDerivAt r (A.symm : E →L[ℝ] E) (f x) ∧
      (∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ ∞ r z) ∧
      (∀ᶠ z in 𝓝 x, r (f z) = z) ∧ (∀ᶠ z in 𝓝 (f x), f (r z) = z) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have m := h.self_of_nhds
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  let p := m.toOpenPartialHomeomorph f a n
  have s : x ∈ p.source := m.mem_toOpenPartialHomeomorph_source a n
  have t : f x ∈ p.target := p.map_source s
  have e : p.symm (f x) = x := p.left_inv s
  refine ⟨p.symm,e,p.hasFDerivAt_symm t (by rw [e]; exact a),?_,?_,?_⟩
  · have c := (p.continuousAt_symm t).tendsto
    rw [e] at c
    have b : (fderiv ℝ f x).IsInvertible := ⟨A,a.fderiv.symm⟩
    have l := (m.continuousAt_fderiv (by simp)).tendsto
    have u : ∀ᶠ z in 𝓝 x, (fderiv ℝ f z).IsInvertible :=
      l (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds b)
    filter_upwards [p.open_target.mem_nhds t,c.eventually h,c.eventually u] with z k j i
    obtain ⟨B,hB⟩ := i
    apply p.contDiffAt_symm (f₀' := B) k _ j
    rw [hB]
    exact (j.differentiableAt (by simp)).hasFDerivAt
  · exact (p.open_source.eventually_mem s).mono fun _ m => p.left_inv m
  exact (p.open_target.eventually_mem t).mono fun _ m => p.right_inv m

end QINilpotent.SmoothExp
