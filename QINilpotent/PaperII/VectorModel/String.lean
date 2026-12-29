module

public import QINilpotent.PaperII.VectorModel.Pair

/-! The vector relation has exact length two. Acting with the raising matrix on the exterior product detects the last non-zero bracket. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
open Serre PeriodicModel
variable {ι : Type*} [DecidableEq ι] [Fintype I] {o : ι} {A : Datum ι}
    {r : Chevalley K (A.base o) (Matrix I I K)} {s : Signs K I}
    {a b : I → K} {q : K}

namespace Signs
variable (s)

theorem block_double (h : X ∈ s.skews) (a : I → K) :
    ⁅s.block a,⁅s.block a,pad X⁆⁆ = -pad (s.wedge a (X *ᵥ a)) := by
  rw [← lie_skew (s.block a) (pad X),s.pad_block h,lie_neg,block_block]

theorem block_triple [CharZero K] (h : X ∈ s.skews) (p : s.form a a = 0) :
    ⁅s.block a,⁅s.block a,⁅s.block a,pad X⁆⁆⁆ = 0 := by
  rw [s.block_double h,lie_neg,lie_skew,s.pad_block (s.wedge_skew _ _),s.wedge_apply,
    s.form_symm (X *ᵥ a),s.skew_orthogonal h,p,zero_smul,zero_smul,sub_zero,map_zero]

omit [DecidableEq I] in
theorem wedge_ne (n : a ≠ 0) {t : K} (nt : t ≠ 0) (k : Y *ᵥ a = 0)
    (w : Y *ᵥ b = t • a) : s.wedge a b ≠ 0 := by
  intro z
  have g : Y * s.wedge a b = 0 := by rw [z,Matrix.mul_zero]
  rw [wedge,Matrix.mul_sub,mul_tensor,mul_tensor,w,k,zero_tensor,sub_zero,smul_tensor] at g
  exact smul_ne_zero nt (s.tensor_ne n) g

end Signs

namespace Line
variable (h : Line s r a 1)
include h

theorem vector_weight (i : Node o) : r.H i *ᵥ a = -(A.bond i.val o : K) • a := by
  rw [h.weight,div_one]

theorem vector_string (i : Node o) :
    r.Y i *ᵥ (r.X i *ᵥ a) = (A.bond i.val o : K) • a := by
  have e := congrArg (fun M => M *ᵥ a) (r.yx i i)
  change ⁅r.Y i,r.X i⁆ *ᵥ a = _ at e
  simp only [Ring.lie_def,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,h.high,
    Matrix.mulVec_zero,sub_zero,ite_true,Matrix.neg_mulVec,h.vector_weight,neg_smul,neg_neg] at e
  exact e

theorem vector_row [CharZero K] (m : Row A o 2) : ExactRow (r.map embed) (s.block a) := by
  intro i e
  rw [m i e]
  change ⁅s.block a,⁅s.block a,⁅s.block a,pad (r.X i)⁆⁆⁆ = 0 ∧
    ⁅s.block a,⁅s.block a,pad (r.X i)⁆⁆ ≠ 0
  refine ⟨s.block_triple (h.letter i) (h.null one_ne_zero),?_⟩
  rw [s.block_double (h.letter i),neg_ne_zero]
  intro q
  exact s.wedge_ne h.ne (Nat.cast_ne_zero.mpr e) (h.high i) (h.vector_string i)
    (pad_injective (q.trans (map_zero pad).symm))

end Line

end QINilpotent.PaperII.OrthogonalModel
