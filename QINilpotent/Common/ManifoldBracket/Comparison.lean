module

public import QINilpotent.Common.ManifoldBracket.Pullback

/-! The logarithmic tangent identification carries Mathlib's bracket on the Lie algebra of the group to the chart bracket. Neither nilpotence nor a grading is needed. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Module Filter Topology VectorField
open scoped ContDiff Manifold

variable {E M G L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)
    (a : ContMDiff 𝓘(ℝ,L) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,L) ∞ e.exp.symm)

variable [LieGroup I ∞ G] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
include a b

set_option backward.isDefEq.respectTransparency false in
theorem tangent_bracket (v w : GroupLieAlgebra I G) :
    e.tangent a b ⁅v,w⁆ = e.ad (e.tangent a b v) (e.tangent a b w) := by
  obtain ⟨x,rfl⟩ := (e.tangent a b).symm.surjective v
  obtain ⟨y,rfl⟩ := (e.tangent a b).symm.surjective w
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : LieGroup I (minSmoothness ℝ 2) G := LieGroup.of_le (n := ∞) (by simp)
  have q := mpullback_mlieBracket (I := 𝓘(ℝ,L)) (I' := I) (f := e.exp) (x₀ := 0)
    (V := mulInvariantVectorField ((e.tangent a b).symm x))
    (W := mulInvariantVectorField ((e.tangent a b).symm y))
    (mdifferentiableAt_mulInvariantVectorField _) (mdifferentiableAt_mulInvariantVectorField _)
    a.contMDiffAt (by simp)
  rw [← mlieBracketWithin_univ (I := 𝓘(ℝ,L)),mlieBracketWithin_eq_lieBracketWithin] at q
  rw [e.pull_field a b,e.pull_field a b,lieBracketWithin_univ] at q
  rw [mpullback,e.derivative_inverse a b,e.zero] at q
  exact q.trans (origin (e.smooth_product a b) x y)

theorem inverse_bracket (v w : L) :
    (e.tangent a b).symm (e.ad v w) = ⁅(e.tangent a b).symm v,(e.tangent a b).symm w⁆ := by
  apply (e.tangent a b).injective
  rw [e.tangent_bracket a b,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end QINilpotent.ExpChart
