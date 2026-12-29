module

public import QINilpotent.PaperII.SymmetricModel.Difference

/-! One diagonal difference generates the entire traceless self-adjoint space. This completes the symmetric pair of the second model. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)
variable [Fintype I] [CharZero K]
variable {N : Submodule K (Matrix I I K)}

theorem differences (t : s.Stable N) (a : i ≠ j) (h : diagDiff K i j ∈ N) (k l : I) :
    diagDiff K k l ∈ N := by
  have f (m : I) : diagDiff K i m ∈ N := by
    by_cases b : i = m
    · simp [diagDiff,b]
    by_cases c : m = j
    · rwa [c]
    apply s.diff_of_sym t b
    have e := t _ (s.rot_mem i m) _ h
    rwa [s.rot_diff_other b c a,Submodule.neg_mem_iff] at e
  have e := N.sub_mem (f l) (f k)
  rwa [diagDiff,diagDiff,sub_sub_sub_cancel_left] at e

theorem simple (d : 3 ≤ Fintype.card I) (m : N ≤ s.traceless)
    (t : s.Stable N) (b : N ≠ ⊥) : s.traceless ≤ N := by
  obtain ⟨i,j,a,h⟩ := s.some_diff d m t b
  have g := s.differences t a h
  refine s.sym_span N i ?_ g
  intro k l c
  have e := t _ (s.rot_mem k l) _ (g k l)
  rwa [s.rot_diff c,N.smul_mem_iff (neg_ne_zero.mpr two_ne_zero)] at e

def symmetric (d : 3 ≤ Fintype.card I) : PeriodicModel.Pair K (Matrix I I K) where
  k := s.skews
  P := s.traceless
  kk := s.kk
  kp := s.kp
  pp := s.pp
  simple _ := s.simple d
  T := pairing K I
  symm := pairing_symm
  inv := pairing_inv
  orthogonal := s.orthogonal
  regularK := s.skew_regular
  regularP := s.self_regular

end Signs

end QINilpotent.PaperII.OrthogonalModel
