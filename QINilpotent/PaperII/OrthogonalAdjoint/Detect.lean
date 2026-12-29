module

public import QINilpotent.PaperII.OrthogonalAdjoint.Wedge

/-! Detection of an elementary rotation in an ideal by a single null vector. There is no dimension restriction in this step. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)
variable [Fintype I]
variable {a b u v : I → K} {N : Submodule K (Matrix I I K)}

theorem null_bracket (h : s.form a a = 0) (b v : I → K) :
    ⁅s.wedge a b,s.wedge a v⁆ =
      -(s.form a b) • s.wedge a v + s.form a v • s.wedge a b := by
  rw [s.lie_wedge (s.wedge_skew _ _),s.wedge_apply,s.wedge_apply,h,zero_smul,zero_sub,
    s.form_symm b a,← neg_smul,s.smul_wedge,s.wedge_sub,s.wedge_smul,s.wedge_smul,
    s.wedge_self,smul_zero,sub_zero]

theorem detect (t : s.Stable N) (m : X ∈ s.skews) (n : X ∈ N)
    (h : s.form a a = 0) (q : s.form (X *ᵥ a) (X *ᵥ a) ≠ 0) (b : I → K) :
    s.wedge a b ∈ N := by
  have g : s.wedge a (X *ᵥ X *ᵥ a) ∈ N := by
    have e := N.neg_mem (t _ (s.wedge_skew a (X *ᵥ a)) _ n)
    rwa [lie_skew,s.lie_wedge m,wedge_self,zero_add] at e
  have e := t _ (s.wedge_skew a b) _ g
  rw [s.null_bracket h,s.form_skew m a (X *ᵥ a)] at e
  exact (N.smul_mem_iff (neg_ne_zero.mpr q)).mp
    ((N.add_mem_iff_right (N.smul_mem _ g)).mp e)

theorem one_rotation [CharZero K] (t : s.Stable N) (a : i ≠ j) (n : s.rot i j ∈ N) :
    s.skews ≤ N := by
  have f (k : I) : s.rot i k ∈ N := by
    by_cases c : i = k
    · simp [c]
    by_cases b : j = k
    · rwa [← b]
    have e := N.neg_mem (t _ (s.rot_mem j k) _ n)
    rwa [lie_skew,s.rot_rot a b c] at e
  apply s.rot_span
  intro k l
  by_cases b : k = l
  · simp [b]
  by_cases c : i = k
  · rw [← c]; exact f l
  by_cases g : i = l
  · rw [← g,s.rot_rev i]; exact N.smul_mem _ (f k)
  have e := t _ (s.rot_mem k i) _ (f l)
  rwa [s.rot_rot (Ne.symm c) g b] at e

end Signs

end QINilpotent.PaperII.OrthogonalModel
