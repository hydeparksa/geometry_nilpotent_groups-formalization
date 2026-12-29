module

public import QINilpotent.PaperII.ShortCoupling.Basic

/-! The prescribed bracket is a Lie bracket. Its even Jacobi identity comes from equivariance, its odd one from the trace calculation. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule


namespace Coupling
variable (c : ClosedGroup M) (p : PolarGroup M) (g : Reversal M J)

variable (d : Context M Y μ α x) (q : μ (coroot α) = 4)
include d q in
theorem leibniz (a b f : Space M) :
    combine d.closed g a (combine d.closed g b f) =
      combine d.closed g (combine d.closed g a b) f +
      combine d.closed g b (combine d.closed g a f) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [even,odd,Prod.fst_add,Submodule.coe_add,map_add,LinearMap.add_apply,
      map_sub,LinearMap.sub_apply]
    rw [br_jacobi,br_skew (r M J _ _) _,g.r_action d.closed d.polar f.1.property,
      g.r_action d.closed d.polar a.1.property,g.r_action d.closed d.polar b.1.property,
      g.r_swap d.closed d.polar b.2 (f.1.val a.2)]
    abel
  · simp only [odd,even,Prod.snd_add,add_apply,map_sub,br_eq,sub_apply,mul_apply_eq_comp]
    have m := d.jacobi q g a.2 b.2 f.2
    rw [g.r_swap d.closed d.polar a.2 f.2,neg_apply,← sub_eq_add_neg] at m
    rw [show r M J b.2 f.2 a.2 = r M J a.2 f.2 b.2 - r M J a.2 b.2 f.2 by
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_zero.mp m))]
    abel

@[instance_reducible] noncomputable def ring : LieRing (Space M) where
  bracket := combine d.closed g
  add_lie := add_left d.closed g
  lie_add := add_right d.closed g
  lie_self := self d.closed d.polar g
  leibniz_lie := leibniz g d q

@[instance_reducible] noncomputable def algebra :
    let _ := ring g d q
    LieAlgebra ℝ (Space M) := by
  intro l
  exact { toModule := inferInstance, lie_smul := smul_right d.closed g }

end Coupling

end QINilpotent.PaperII.Spherical
