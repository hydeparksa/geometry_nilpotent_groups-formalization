module

public import QINilpotent.PaperII.Strings.Turn

/-! The half-turn about a root plane fixes the corresponding
wall pointwise and inverts the coroot. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

noncomputable def weyl (X : V →L[ℝ] V) := flow (X - X†) (Real.pi/2)

theorem skew_axis (X : V →L[ℝ] V) : (X - X†)† = -(X - X†) := by
  rw [map_sub,ContinuousLinearMap.adjoint_adjoint,neg_sub]

theorem UnitLowering.weyl_mem (u : UnitLowering G α X) (c : Chamber G D) :
    weyl X ∈ principal (K G) :=
  c.closed.skew_principal ((alg G).sub_mem u.1.1 (adj_alg c.closed c.polar u.1.1)) (skew_axis X) _

theorem weyl_turn (X A : V →L[ℝ] V) :
    rot (weyl X) A = turn (X-X†) A (Real.pi/2) := by
  rw [weyl,rot_eq,adj_flow,skew_axis,turn,show flow (-(X-X†)) (Real.pi/2) =
    flow (X-X†) (-(Real.pi/2)) by rw [flow,flow,smul_neg,neg_smul]]

theorem wall (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (H : T) (z : α H = 0) : rot (weyl X) H.val = H.val := by
  rw [weyl_turn]
  apply fixed
  rw [br_skew,map_sub,a.2,c.torus.adj_root c.closed c.polar a |>.2 H,
    neg_neg,LinearMap.neg_apply,z,neg_zero,zero_smul,zero_smul,sub_zero,neg_zero]

theorem UnitLowering.invert (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0) :
    rot (weyl X) (coroot α).val = -(coroot α).val := by
  rw [weyl_turn]
  apply half_turn (B := X + X†)
  · rw [br_skew,map_sub,lower_relation h u.1,upper_relation c h u.1,neg_smul,neg_sub,
      sub_neg_eq_add,smul_add,add_comm]
  rw [map_sub br,LinearMap.sub_apply,map_add,map_add,br_eq X X,br_eq (X†) (X†),sub_self,
    sub_self,zero_add,add_zero,br_skew X,u.sl2 c h,neg_smul,two_smul]
  abel

theorem UnitLowering.conjugate (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (H : T) : rot (weyl X) H.val = H.val - α H • (coroot α).val := by
  have p := wall c u.1 (H - (α H / 2) • coroot α) (by
    rw [map_sub,map_smul,smul_eq_mul,coroot_value h,div_mul_cancel₀ _ two_ne_zero,sub_self])
  rw [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,u.invert c h,smul_neg,
    sub_neg_eq_add] at p
  rw [← add_halves (α H),add_smul,← sub_sub]
  exact eq_sub_of_add_eq p

theorem UnitLowering.normalises (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0) :
    Normalises G T (weyl X) := by
  refine ⟨principal_sub _ (u.weyl_mem c),fun A m => ?_⟩
  have e := u.conjugate c h ⟨A,m⟩
  exact e.symm ▸ T.sub_mem m (T.smul_mem _ (coroot α).property)

end QINilpotent.PaperII.Strings
