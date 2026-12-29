module

public import QINilpotent.PaperII.Strings.Coroot

/-! The normalised commutator relations of mult:sl2.
Apply them both to vectors and to operators. -/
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

theorem lower_relation (h : α ≠ 0) (a : X ∈ rootSpace G T (-α)) :
    br (coroot α).val X = -(2 : ℝ) • X := by
  rw [a.2,LinearMap.neg_apply,coroot_value h]

theorem upper_relation (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α)) :
    br (coroot α).val (X†) = (2 : ℝ) • (X†) := by
  have b := congrArg (fun A : V →L[ℝ] V => A†) (lower_relation h a)
  change (br (coroot α).val X)† = (_ • X)† at b
  rw [br_adj,adj_smul,neg_smul] at b
  have sym : (coroot α).val† = (coroot α).val := c.torus.sym (coroot α).property
  rw [sym] at b
  rw [br_skew,b,neg_neg]

theorem commutator (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α)) :
    br (X†) X = dot α X X • (coroot α).val := by
  rw [c.torus.root_commutator c.closed c.polar a,dot_apply,coroot,Submodule.coe_smul,
    smul_smul,mul_comm (factor α),mul_assoc,mul_inv_cancel₀ (factor_pos h).ne',mul_one]

theorem UnitLowering.sl2 (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0) :
    br (X†) X = (coroot α).val := by rw [commutator c h u.1,u.2,one_smul]

omit [FiniteDimensional ℝ V] in
theorem apply_br {Z : V →L[ℝ] V} (f : br X Y = Z) (x : V) :
    X (Y x) = Y (X x) + Z x := by
  have e : X (Y x) - Y (X x) = Z x := DFunLike.congr_fun f x
  exact sub_eq_iff_eq_add'.mp e

theorem UnitLowering.horizontal (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0) :
    Ladder X.toLinearMap (X†).toLinearMap (coroot α).val.toLinearMap where
  ef := apply_br (u.sl2 c h)
  hf a := by
    change (coroot α).val (X a) = X ((coroot α).val a) - (2 : ℝ) • X a
    rw [apply_br (lower_relation h u.1),neg_smul,sub_eq_add_neg]
    rfl
  he := apply_br (upper_relation c h u.1)

theorem UnitLowering.commutator (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0) :
    Ladder (br X) (br (X†)) (br (coroot α).val) where
  ef a := by rw [br_jacobi,u.sl2 c h,add_comm]
  hf a := by
    rw [br_jacobi,lower_relation h u.1,map_smul br,LinearMap.smul_apply,neg_smul,
      sub_eq_add_neg,add_comm]
  he a := by rw [br_jacobi,upper_relation c h u.1,map_smul br,LinearMap.smul_apply,add_comm]

end QINilpotent.PaperII.Strings
