module

public import QINilpotent.PaperII.MatrixGroup.Intermediate
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! The trace form and the Frobenius scalar product. The norm on
continuous operators remains the operator norm throughout. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}

noncomputable def tr : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)

omit [FiniteDimensional ℝ V] in
theorem cyclic (X Y : V →L[ℝ] V) : tr (X*Y) = tr (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

omit [FiniteDimensional ℝ V] in
theorem tr_br (X Y Z : V →L[ℝ] V) : tr (br X Y * Z) = tr (X * br Y Z) := by
  rw [br_eq,br_eq,sub_mul,mul_sub,map_sub,map_sub,mul_assoc,mul_assoc,cyclic Y,mul_assoc]

omit [FiniteDimensional ℝ V] in
theorem tr_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (X : V →L[ℝ] V) :
    tr X = ∑ j, ⟪b j, X (b j)⟫ := LinearMap.trace_eq_sum_inner X.toLinearMap b

theorem tr_adj (X : V →L[ℝ] V) : tr (X†) = tr X := by
  let b := stdOrthonormalBasis ℝ V
  rw [tr_sum b,tr_sum b X]
  exact Finset.sum_congr rfl fun j _ => (ContinuousLinearMap.adjoint_inner_right X _ _).trans
    (real_inner_comm _ _)

noncomputable def frob : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => tr (X† * Y))
    (fun X Y Z => by rw [map_add,add_mul,map_add])
    (fun t X Y => by rw [adj_smul,smul_mul_assoc,map_smul])
    (fun X Y Z => by rw [mul_add,map_add])
    (fun t X Y => by rw [mul_smul_comm,map_smul])

theorem frob_eq (X Y : V →L[ℝ] V) : frob X Y = tr (X† * Y) := rfl

theorem frob_symm (X Y : V →L[ℝ] V) : frob X Y = frob Y X := by
  rw [frob_eq,frob_eq,← tr_adj (X† * Y),adj_mul,ContinuousLinearMap.adjoint_adjoint]

theorem frob_adj (X Y : V →L[ℝ] V) : frob (X†) (Y†) = frob X Y := by
  rw [frob_symm X,frob_eq,frob_eq,ContinuousLinearMap.adjoint_adjoint,cyclic]

theorem frob_br (X Y Z : V →L[ℝ] V) : frob (br X Y) Z = frob Y (br (X†) Z) := by
  rw [frob_eq,br_adj,tr_br,frob_eq]

theorem frob_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (X Y : V →L[ℝ] V) :
    frob X Y = ∑ j, ⟪X (b j), Y (b j)⟫ := by
  rw [frob_eq,tr_sum b]
  exact Finset.sum_congr rfl fun j _ => ContinuousLinearMap.adjoint_inner_right X _ _

theorem frob_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (X : V →L[ℝ] V) :
    frob X X = ∑ j, ‖X (b j)‖^2 := by simp only [frob_sum b,real_inner_self_eq_norm_sq]

theorem frob_nonneg (X : V →L[ℝ] V) : 0 ≤ frob X X := by
  rw [frob_sq (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_zero (h : frob X X = 0) : X = 0 := by
  let b := stdOrthonormalBasis ℝ V
  rw [frob_sq b,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
  exact ext_basis b (fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ _))))

theorem frob_pos (h : X ≠ 0) : 0 < frob X X :=
  (frob_nonneg X).lt_of_ne (fun e => h (frob_zero e.symm))

end QINilpotent.PaperII.Roots
