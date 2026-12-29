module

public import QINilpotent.PaperII.ShortMoment.Basic

/-! Taking transposes exchanges the arguments of the moment. The derived algebra acts on the two arguments by the natural and contragredient representations. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Y A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}

theorem trace_ext (c : ClosedGroup M) (p : PolarGroup M)
    (a : X ∈ derived (alg M)) (b : Y ∈ derived (alg M))
    (h : ∀ Z ∈ derived (alg M), tr (X*Z) = tr (Y*Z)) : X = Y := by
  apply sub_eq_zero.mp
  apply (stable_alg c p).derived_stable.separate (Submodule.sub_mem _ a b)
  intro Z m
  rw [sub_mul,map_sub,h Z m,sub_self]

theorem moment_adjoint (c : ClosedGroup M) (p : PolarGroup M) (v w : V) :
    (moment M v w)† = moment M w v := by
  refine trace_ext c p ((stable_alg c p).derived_stable (moment_mem _ _ _)) (moment_mem _ _ _)
    (fun X h => ?_)
  rw [← frob_eq,moment_frob h,moment_trace c p h]

theorem moment_bracket (c : ClosedGroup M) (p : PolarGroup M)
    (a : X ∈ derived (alg M)) (v w : V) :
    br X (moment M v w) = moment M (X v) w - moment M v ((X†) w) := by
  have s : BracketClosed (alg M) := fun _ _ h g => c.bracket h g
  refine trace_ext c p (s.ideal.closed a (moment_mem _ _ _))
    (Submodule.sub_mem _ (moment_mem _ _ _) (moment_mem _ _ _)) (fun Y b => ?_)
  rw [br_skew,neg_mul,map_neg,tr_br,moment_trace c p (s.ideal.closed a b),
    sub_mul,map_sub,moment_trace c p b,moment_trace c p b,
    ContinuousLinearMap.adjoint_inner_left,br_eq,sub_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_right,neg_sub]

end QINilpotent.PaperII.Spherical
