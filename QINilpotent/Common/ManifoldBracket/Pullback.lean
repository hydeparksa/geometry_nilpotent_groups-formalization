module

public import QINilpotent.Common.ManifoldBracket.Tangent

/-! In exponential coordinates the left invariant field associated to the logarithmic tangent v is x ↦ ψ(x)v. This follows by the chain rule for a translated exponential. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Module Filter Topology VectorField
open scoped ContDiff Manifold

variable {E M G L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)
    (a : ContMDiff 𝓘(ℝ,L) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,L) ∞ e.exp.symm)

variable [LieGroup I ∞ G]
include a b

theorem push_field (x v : L) :
    mfderiv I 𝓘(ℝ,L) e.exp.symm (e.exp x)
      (mulInvariantVectorField (I := I) (G := G) ((e.tangent a b).symm v) (e.exp x)) =
    e.invariant v x := by
  let m := (e.exp x * ·)
  have d : MDifferentiable I I m :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiable (by simp)
  have q := mfderiv_comp 0 (b.mdifferentiable (by simp) (m (e.exp 0)))
    ((d.comp (a.mdifferentiable (by simp))) 0)
  rw [mfderiv_eq_fderiv] at q
  rw [mfderiv_comp (I' := I) _ (d (e.exp 0)) (a.mdifferentiable (by simp) 0)] at q
  let R (g : G) : L := mfderiv I 𝓘(ℝ,L) e.exp.symm (m g)
    (mfderiv I I m g (tangentSpaceCast I (e.exp 0) g (mfderiv 𝓘(ℝ,L) I e.exp 0 v)))
  have eq : R (e.exp 0) = e.invariant v x := DFunLike.congr_fun q.symm v
  rw [e.zero] at eq
  have t : m 1 = e.exp x := mul_one _
  unfold R at eq
  rw [t] at eq
  exact eq

set_option backward.isDefEq.respectTransparency false in
theorem pull_field (v : L) :
    mpullback 𝓘(ℝ,L) I e.exp (mulInvariantVectorField ((e.tangent a b).symm v)) =
    fun x => e.invariant v x := by
  funext x
  rw [mpullback,e.derivative_inverse a b]
  exact e.push_field a b x v

end QINilpotent.ExpChart
