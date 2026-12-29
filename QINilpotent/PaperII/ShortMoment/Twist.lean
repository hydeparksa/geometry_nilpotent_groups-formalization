module

public import QINilpotent.PaperII.ShortMoment.Action
public import QINilpotent.PaperII.Spherical.Data

/-! Twisting the moment by a reversal gives the skew equivariant bracket on two horizontal vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Y A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}

noncomputable def r (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) :
    V →ₗ[ℝ] V →ₗ[ℝ] (V →L[ℝ] V) := (moment M).compl₂ J.toLinearMap

theorem r_apply (v w : V) : r M J v w = moment M v (J w) := rfl

namespace Reversal
variable (g : Reversal M J) (c : ClosedGroup M) (p : PolarGroup M)
theorem r_mem (_g : Reversal M J) (v w : V) : r M J v w ∈ derived (alg M) := moment_mem _ _ _

theorem r_trace (_g : Reversal M J) (c : ClosedGroup M) (p : PolarGroup M)
    (a : X ∈ derived (alg M)) (v w : V) : tr (r M J v w * X) = ⟪J w,X v⟫ :=
  moment_trace c p a v (J w)

include g c p

theorem r_swap (v w : V) : r M J w v = -r M J v w := by
  refine trace_ext c p (g.r_mem _ _) (Submodule.neg_mem _ (g.r_mem _ _)) (fun X h => ?_)
  rw [g.r_trace c p h,neg_mul,map_neg,g.r_trace c p h,
    ← g.symm,ContinuousLinearMap.adjoint_inner_left,g.twist _ h,inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right]
  rw [g.symm,real_inner_comm]

theorem r_action (a : X ∈ derived (alg M)) (v w : V) :
    br X (r M J v w) = r M J (X v) w + r M J v (X w) := by
  rw [r_apply,r_apply,r_apply,moment_bracket c p a,g.twist _ a,map_neg,sub_eq_add_neg]

theorem r_adjoint (v w : V) : (r M J v w)† = -r M J (J v) (J w) := by
  rw [← g.r_swap c p (J v) (J w),r_apply,r_apply,moment_adjoint c p,g.square]

end Reversal

end QINilpotent.PaperII.Spherical
