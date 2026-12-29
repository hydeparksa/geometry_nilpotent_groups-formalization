module

public import QINilpotent.PaperI.ExampleLaw.System
public import QINilpotent.PaperI.ThresholdWalk.Legs

/-! Four rotations of the horizontal plane. The first row is the signed axis selected in the plane walk. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis.Turn
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

abbrev Direction := Bool × Bool

def rev (d : Direction) : Direction := (d.1, if d.1 then !d.2 else d.2)

variable (d : Direction)

@[simp] theorem rev_rev : rev (rev d) = d := by
  rcases d with ⟨_|_,_|_⟩ <;> rfl

noncomputable def act (d : Direction) (v : Plane) : Plane :=
  match d with
  | (false,false) => v
  | (false,true) => (-v.1,-v.2)
  | (true,false) => (v.2,-v.1)
  | (true,true) => (-v.2,v.1)

noncomputable def linear : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := act d
    map_add' := by intro x y; rcases d with ⟨_|_,_|_⟩ <;> ext <;> simp [act,add_comm]
    map_smul' := by intro c x; rcases d with ⟨_|_,_|_⟩ <;> ext <;> simp [act]
  }

theorem linear_apply (x : Plane) : linear d x = act d x := rfl

@[simp] theorem cancel (x : Plane) : linear (rev d) (linear d x) = x := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [linear_apply,act,rev]

@[simp] theorem norm (x : Plane) : ‖linear d x‖ = ‖x‖ := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [linear_apply,act,Prod.norm_def,max_comm]

theorem det (x y : Plane) : area (linear d x) (linear d y) = area x y := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [linear_apply,act,area] <;> ring

noncomputable def mat : FrameMap :=
  (linear d |>.comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
    (ContinuousLinearMap.snd ℝ Plane ℝ)

theorem mat_apply (x : V) : mat d x = (linear d x.1,x.2) := rfl

@[simp] theorem mat_cancel (x : V) : mat (rev d) (mat d x) = x := by simp [mat_apply]

@[simp] theorem mat_norm (x : V) : ‖mat d x‖ = ‖x‖ := by
  rw [mat_apply,Prod.norm_def,Prod.norm_def x]
  exact congrArg (fun r => max r ‖x.2‖) (norm d x.1)

theorem op : ‖mat d‖ ≤ 1 := (mat d).opNorm_le_bound zero_le_one fun v => by simp

theorem row : (((mat d X).1.1,(mat d Y).1.1) : Plane) = Threshold.Walk.axis d := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [mat_apply,linear_apply,Threshold.Walk.axis,act,X,Y]

end QINilpotent.PaperI.Examples.Heis.Turn
