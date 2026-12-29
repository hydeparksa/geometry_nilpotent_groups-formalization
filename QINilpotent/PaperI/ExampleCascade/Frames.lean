module

public import QINilpotent.PaperI.ExampleCascade.Partial

/-! The cumulative contact frames and the summable distortion estimate required by the smooth convergence theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

namespace Schedule
variable (P : Schedule)


noncomputable def J (s : Ω) : ℕ → H → FrameMap
  | 0 => fun _ => ContinuousLinearMap.id ℝ V
  | i+1 => fun g => ((P.block i).frame (P.whereAt s i) (P.u s i g)).comp (J s i g)

theorem frame (s : Ω) (i : ℕ) : Frame (P.u s i) (P.J s i) := by
  induction i with
  | zero =>
    rw [funext (P.start s)]
    exact ⟨contDiff_id,contDiff_const,fun h => h⟩
  | succ i h =>
    rw [P.step]
    exact ((P.block i).framed (P.whereAt s i)).comp h

theorem step_J (s : Ω) (i : ℕ) (g : H) :
    P.J s (i+1) g = P.J s i g + P.t i •
      ((P.block i).response (P.whereAt s i) (P.u s i g)).comp (P.J s i g) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem contact (s : Ω) (i : ℕ) (g : H) {v : V} (hv : v.2 = 0) :
    (P.J s i g v).2 = 0 := by
  induction i with
  | zero => exact hv
  | succ i h => exact (P.block i).contact _ _ h

noncomputable def K := exp (2*D.B*∑' i, P.t i)

theorem bi (s : Ω) (i : ℕ) : Bi e (P.u s i) P.K := by
  have hh : Bi e (P.u s i) (exp (2*D.B*∑ j ∈ Finset.range i, P.t j)) := by
    induction i with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,mul_zero,exp_zero,funext (P.start s)]
      exact ⟨le_rfl,fun _ _ => by simp,fun _ _ => by simp,fun x => ⟨x,rfl⟩⟩
    | succ i h =>
      rw [P.step,Finset.sum_range_succ,mul_add,add_comm,exp_add]
      exact Turn.compose ((P.block i).bi _) h
  exact enlarge hh (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (P.summable.sum_le_tsum _ (fun j _ => P.nonneg j)) (by have := D.B_pos; positivity)))

noncomputable def seq : Iteration Ω where
  t := P.t
  pos := P.nonneg
  sum := P.summable
  u := P.u
  B := P.J
  A s i := (P.block i).response (P.whereAt s i)
  based := P.based
  frame := P.frame
  K := P.K
  bi := P.bi
  smooth _ _ := Block.field _ _
  jets n := by
    obtain ⟨a,ha,h⟩ := Block.jets n
    exact ⟨a,ha,fun _ _ => h _ _⟩
  start _ _ := rfl
  step := P.step_J

end Schedule

end QINilpotent.PaperI.Examples.Pulse
