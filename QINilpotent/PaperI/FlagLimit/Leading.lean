module

public import QINilpotent.PaperI.FlagLimit.Weights

/-! The weight-two part is again a triple tensor. Skewness and the cyclic identity are checked on the chosen basis. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

abbrev Trilinear (V Z : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] := V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] Z

def swapLast (A : Trilinear V Z) : Trilinear V Z :=
  LinearMap.lflip.toLinearMap.comp A

def turn (A : Trilinear V Z) := (swapLast A).flip

noncomputable def part : Trilinear V Z := f.e.constr ℝ fun i =>
  f.e.constr ℝ fun j => f.e.constr ℝ fun k =>
    if f.w i + f.w j + f.w k = 2 then t.T (f.e i) (f.e j) (f.e k) else 0

theorem on_basis (i j k : ι) : f.part (f.e i) (f.e j) (f.e k) =
    if f.w i + f.w j + f.w k = 2 then t.T (f.e i) (f.e j) (f.e k) else 0 := by
  simp [part]

theorem skew_part : f.part = -swapLast f.part := by
  refine f.e.ext fun i => f.e.ext fun j => f.e.ext fun k => ?_
  change f.part (f.e i) (f.e j) (f.e k) = -f.part (f.e i) (f.e k) (f.e j)
  rw [on_basis,on_basis,add_right_comm (f.w i) (f.w j)]
  split
  · exact t.skew _ _ _
  · rw [neg_zero]

theorem cyclic_part : f.part + turn f.part + turn (turn f.part) = 0 := by
  refine f.e.ext fun i => f.e.ext fun j => f.e.ext fun k => ?_
  change f.part (f.e i) (f.e j) (f.e k) + f.part (f.e j) (f.e k) (f.e i) +
    f.part (f.e k) (f.e i) (f.e j) = 0
  rw [on_basis,on_basis,on_basis,add_comm (f.w j + f.w k),← add_assoc,
    add_comm (f.w k) (f.w i),add_right_comm (f.w i) (f.w k)]
  split
  · exact t.cyclic _ _ _
  · simp

noncomputable def leading : Triple V Z where
  T := f.part
  skew x y z := congrArg (fun A : Trilinear V Z => A x y z) f.skew_part
  cyclic x y z := congrArg (fun A : Trilinear V Z => A x y z) f.cyclic_part

theorem leading_basis (i j k : ι) : f.leading.T (f.e i) (f.e j) (f.e k) =
    if f.w i + f.w j + f.w k = 2 then t.T (f.e i) (f.e j) (f.e k) else 0 :=
  f.on_basis i j k

end Frame

end QINilpotent.PaperI.Flag
