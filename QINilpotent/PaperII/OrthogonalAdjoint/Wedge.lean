module

public import QINilpotent.PaperII.OrthogonalLayers.Conclusion

/-! The elementary exterior product and the adjoint action. These identities also apply to null vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)
variable {a b c d : I → K}
variable {u v w : I → K}

@[simp] theorem wedge_self (u : I → K) : s.wedge u u = 0 := sub_self _

theorem wedge_swap (u v : I → K) : s.wedge v u = -s.wedge u v := by rw [wedge,wedge,neg_sub]

theorem wedge_add (u v w : I → K) : s.wedge u (v+w) = s.wedge u v + s.wedge u w := by
  ext
  simp only [wedge,Matrix.sub_apply,Matrix.add_apply,tensor_apply,Pi.add_apply]
  ring

theorem wedge_smul (t : K) (u v : I → K) : s.wedge u (t • v) = t • s.wedge u v := by
  rw [wedge,smul_tensor,tensor_smul,← smul_sub,wedge]

theorem add_wedge (u v w : I → K) : s.wedge (u+v) w = s.wedge u w + s.wedge v w := by
  rw [s.wedge_swap w,s.wedge_add,s.wedge_swap u w,s.wedge_swap v w,neg_add,neg_neg,neg_neg]

theorem smul_wedge (t : K) (u v : I → K) : s.wedge (t • u) v = t • s.wedge u v := by
  rw [wedge,smul_tensor,tensor_smul,← smul_sub,wedge]

theorem wedge_sub (u v w : I → K) : s.wedge u (v-w) = s.wedge u v - s.wedge u w := by
  rw [sub_eq_add_neg,← neg_one_smul K w,s.wedge_add,s.wedge_smul,neg_one_smul,sub_eq_add_neg]

variable [Fintype I]

theorem form_add (u v w : I → K) : s.form u (v+w) = s.form u v + s.form u w :=
  dotProduct_add _ _ _

theorem form_sub (u v w : I → K) : s.form u (v-w) = s.form u v - s.form u w :=
  dotProduct_sub _ _ _

theorem form_skew (h : X ∈ s.skews) (u v : I → K) :
    s.form u (X *ᵥ v) = -s.form (X *ᵥ u) v := by
  have t := Matrix.trace_mul_comm X (s.tensor v u)
  rwa [s.skew_mul h,s.mul_tensor,Matrix.trace_neg,s.trace_tensor,s.trace_tensor] at t

theorem lie_wedge [DecidableEq I] (h : X ∈ s.skews) (u v : I → K) :
    ⁅X,s.wedge u v⁆ = s.wedge (X *ᵥ u) v + s.wedge u (X *ᵥ v) := by
  rw [wedge,lie_sub,s.tensor_lie h,s.tensor_lie h,wedge,wedge]
  abel

end Signs

end QINilpotent.PaperII.OrthogonalModel
