module

public import QINilpotent.Common.ManifoldBracket.Fields

/-! The commutator of the invariant fields evaluated at zero equals the derivative of conjugation in the chart. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Module Filter Topology VectorField
open scoped ContDiff Manifold

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product)

include law

theorem twice_derivative (v w : L) :
    fderiv ℝ (e.invariant w) 0 v + fderiv ℝ (e.invariant w) 0 v = e.ad v w := by
  let T := fderiv ℝ (e.invariant w) 0
  have a : HasFDerivAt (e.invariant w) T 0 :=
    ((invariant_smooth law w).differentiable (by simp) _).hasFDerivAt
  have b : HasFDerivAt (e.invariant w) T (-(0:L)) := by rwa [neg_zero]
  have z := b.comp 0 (hasFDerivAt_id (𝕜 := ℝ) (0:L)).neg
  have eq : (fun x => e.invariant w x - e.invariant w (-x)) = e.ad.flip w :=
    funext fun x => odd_psi law x w
  have a' : HasFDerivAt (e.ad.flip w) (T - T.comp (-ContinuousLinearMap.id ℝ L)) 0 := by
    rw [← eq]
    exact a.fun_sub z
  have d := congrArg (fun U : L →L[ℝ] L => U v) (a'.unique (e.ad.flip w).hasFDerivAt)
  simpa [T] using d

theorem origin (v w : L) :
    lieBracket ℝ (e.invariant v) (e.invariant w) 0 = e.ad v w := by
  rw [lieBracket,invariant_zero law,invariant_zero law]
  have a := twice_derivative law v w
  have b := twice_derivative law w v
  rw [ad_skew law w] at b
  apply (smul_right_injective L (by norm_num : (2:ℝ) ≠ 0))
  dsimp only
  rw [smul_sub,two_smul ℝ,two_smul ℝ,two_smul ℝ,a,b,sub_neg_eq_add]

end QINilpotent.ExpChart
