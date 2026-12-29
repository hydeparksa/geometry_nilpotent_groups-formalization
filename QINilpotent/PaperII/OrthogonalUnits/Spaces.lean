module

public import QINilpotent.PaperII.OrthogonalUnits.Signs

/-! The skew-adjoint and traceless self-adjoint spaces. Reflection reverses brackets, which gives all three closure assertions. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)

def skews := LinearMap.ker (s.reflect + LinearMap.id)

theorem mem_skews : X ∈ s.skews ↔ s.reflect X = -X := by
  rw [skews,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply,eq_neg_iff_add_eq_zero]

theorem skew_entry (h : X ∈ s.skews) (i j : I) : X j i = -(s.σ i j * X i j) := by
  have t := congrArg (fun M => M j i) (s.mem_skews.mp h)
  change s.σ j i * X i j = -X j i at t
  rw [s.σ_symm,t,neg_neg]

theorem skew_diag [CharZero K] (h : X ∈ s.skews) (i : I) : X i i = 0 := by
  have t := s.skew_entry h i i
  rw [σ_self,one_mul,eq_neg_iff_add_eq_zero,← two_mul] at t
  exact (mul_eq_zero.mp t).resolve_left two_ne_zero

variable [Fintype I]

def traceless := LinearMap.ker (s.reflect - LinearMap.id) ⊓ LinearMap.ker (traceLinearMap I K K)

theorem mem_traceless : X ∈ s.traceless ↔ s.reflect X = X ∧ X.trace = 0 := by
  rw [traceless,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.id_apply,sub_eq_zero]
  rfl

theorem self_entry (h : X ∈ s.traceless) (i j : I) : X j i = s.σ i j * X i j := by
  rw [s.σ_symm]
  exact congrArg (fun M => M j i) (s.mem_traceless.mp h).1.symm

variable [DecidableEq I]

theorem kk (h : X ∈ s.skews) (g : Y ∈ s.skews) : ⁅X,Y⁆ ∈ s.skews := by
  rw [mem_skews,reflect_lie,s.mem_skews.mp h,s.mem_skews.mp g,neg_lie,lie_neg,neg_neg,
    lie_skew]

theorem kp (h : X ∈ s.skews) (g : Y ∈ s.traceless) : ⁅X,Y⁆ ∈ s.traceless := by
  rw [mem_traceless,reflect_lie,s.mem_skews.mp h,(s.mem_traceless.mp g).1,lie_neg,lie_skew]
  refine ⟨rfl,?_⟩
  rw [Ring.lie_def,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem pp (h : X ∈ s.traceless) (g : Y ∈ s.traceless) : ⁅X,Y⁆ ∈ s.skews := by
  rw [mem_skews,reflect_lie,(s.mem_traceless.mp g).1,(s.mem_traceless.mp h).1,lie_skew]

end Signs

end QINilpotent.PaperII.OrthogonalModel
