module

public import QINilpotent.PaperI.ExampleCascade.Parameters

/-! The finite cocycle as a sequence of compositions. The evaluation point of a new packet contains the product of all previous displacements. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

namespace Schedule
variable (P : Schedule)


noncomputable def act (g : H) (s : Ω) : Ω := P.twist.motion.act g s

theorem act_apply (g : H) (s : Ω) (i : ℕ) :
    P.act g s i = (P.block i).act (s i) g := rfl

@[simp] theorem act_one (s : Ω) : P.act 1 s = s := P.twist.motion.one _
@[simp] theorem act_mul (g h : H) (s : Ω) :
    P.act (g*h) s = P.act h (P.act g s) := P.twist.motion.mul _ _ _

noncomputable def b (s : Ω) : ℕ → H
  | 0 => 1
  | i+1 => b s i * (P.block i).disp ((P.block i).act (s i) (b s i))

noncomputable def whereAt (s : Ω) (i : ℕ) := (P.block i).act (s i) (P.b s i)

theorem b_zero (s : Ω) : P.b s 0 = 1 := rfl

theorem next (s : Ω) (i : ℕ) :
    P.b s (i+1) = P.b s i * (P.block i).disp (P.whereAt s i) := rfl

theorem continuous_b (i : ℕ) : Continuous (fun s => P.b s i) := by
  induction i with
  | zero => exact continuous_const
  | succ i h =>
    exact h.mul ((P.block i).continuous_disp.comp
      ((P.block i).continuous_act (continuous_apply i) h))

theorem continuous_whereAt (i : ℕ) : Continuous (fun s => P.whereAt s i) :=
  (P.block i).continuous_act (continuous_apply i) (P.continuous_b i)

noncomputable def u (s : Ω) (i : ℕ) (g : H) := (P.b s i)⁻¹ * (g * P.b (P.act g s) i)

theorem law (s : Ω) (i : ℕ) (g h : H) :
    P.u s i (g*h) = P.u s i g * P.u (P.act g s) i h := by
  simp [u,mul_assoc]

theorem continuous_u (i : ℕ) (g : H) : Continuous (fun s => P.u s i g) :=
  (P.continuous_b i).inv.mul
    (continuous_const.mul ((P.continuous_b i).comp (P.twist.motion.shift g)))

@[simp] theorem based (s : Ω) (i : ℕ) : P.u s i 1 = 1 := by simp [u]

@[simp] theorem start (s : Ω) (g : H) : P.u s 0 g = g := by simp [u,P.b_zero]

theorem where_shift (s : Ω) (i : ℕ) (g : H) :
    P.whereAt (P.act g s) i = (P.block i).act (P.whereAt s i) (P.u s i g) := by
  rw [whereAt,whereAt,act_apply,← Block.act_mul,← Block.act_mul,u,mul_inv_cancel_left]

theorem step (s : Ω) (i : ℕ) :
    P.u s (i+1) = (P.block i).base (P.whereAt s i) ∘ P.u s i := by
  funext g
  rw [u,P.next,P.next,P.where_shift,Function.comp_apply,Block.base]
  simp only [u,mul_inv_rev,mul_assoc]

end Schedule

end QINilpotent.PaperI.Examples.Pulse
