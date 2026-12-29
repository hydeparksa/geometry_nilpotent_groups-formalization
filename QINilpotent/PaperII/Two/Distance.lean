module

public import QINilpotent.PaperII.Decay.Criterion
public import QINilpotent.PaperII.Character.Trace

/-! Use the basis of the two axes in the energy criterion. The squared
distance to the identity involves the lengths of the columns and the
trace, with the same formula on both components. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

open Energy Variation
variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {a : V ≃ₗ[ℝ] V} {s t : ℝ} {x y : V}

omit [Fintype ι] in
theorem no_rank : Projected.noRankOne (⊥ : Submodule ℝ (EuclideanSpace ℝ (ι × ι))) := by
  intro u ξ hu hξ h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hξ
  apply mul_ne_zero (show u j ≠ 0 from hj) (show ξ k ≠ 0 from hk)
  exact Complex.ext (congrArg (fun z : EuclideanSpace ℝ (ι × ι) => z (j,k))
    ((Submodule.mem_bot ℝ).mp h.1)) (congrArg (fun z : EuclideanSpace ℝ (ι × ι) => z (j,k))
    ((Submodule.mem_bot ℝ).mp h.2))

noncomputable def column (v : Basis ι ℝ V) (x : V) := ∑ k, (v.coord k x)^2

omit [FiniteDimensional ℝ V] in
theorem shifted (v : Basis ι ℝ V) (x : V) (j : ι) :
    column v (x-v j) = column v x + 1 - 2 * v.coord j x := by
  classical
  have t (k : ι) : (v.coord k (x-v j))^2 = (v.coord k x)^2 +
      (if j=k then 1 else 0) - (if j=k then 2 * v.coord k x else 0) := by
    rw [map_sub,Basis.coord_apply v k (v j),Basis.repr_self_apply]
    split <;> ring
  simp only [column,t,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp

theorem distance (v : Basis ι ℝ V) (a : V ≃ₗ[ℝ] V) :
    ‖normalPart v ⊥ (operator a - 1)‖^2 =
      (∑ j, column v (a (v j))) + Fintype.card ι - 2 * LinearMap.trace ℝ V a.toLinearMap := by
  classical
  simp only [normalPart,Submodule.bot_orthogonal_eq_top,Submodule.starProjection_top,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type_right]
  have z (j : ι) : ∑ k, ‖entries v (operator a-1) (k,j)‖^2 = column v (a (v j)-v j) := by
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  simp_rw [z,shifted]
  rw [LinearMap.trace_eq_matrix_trace ℝ v,Matrix.trace,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.mul_sum]
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,Basis.coord_apply]

omit [FiniteDimensional ℝ V] in
theorem column_scale (v : Basis ι ℝ V) (j : ι) (s : ℝ) : column v (s • v j) = s^2 := by
  classical
  simp only [column,map_smul,Basis.coord_apply,Basis.repr_self_apply,smul_eq_mul]
  simp [mul_ite,ite_pow]

theorem two_distance (v : Basis (Fin 2) ℝ V) (hx : v 0 = x) (hy : v 1 = y)
    (c : (a x = s • x ∧ a y = t • y) ∨ (a x = s • y ∧ a y = t • x)) :
    ‖normalPart v ⊥ (operator a - 1)‖^2 =
      s^2+t^2+2-2*LinearMap.trace ℝ V a.toLinearMap := by
  subst x y
  rw [distance,Fin.sum_univ_two,Fintype.card_fin]
  rcases c with ⟨u,w⟩ | ⟨u,w⟩ <;> rw [u,w,column_scale,column_scale] <;> norm_num

end QINilpotent.PaperII.Two
