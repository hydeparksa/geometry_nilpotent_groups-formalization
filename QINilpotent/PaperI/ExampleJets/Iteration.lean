module

public import QINilpotent.PaperI.ExampleJets.Limit

/-! A family of successive compositions in left frames. At any fixed order the highest derivative so far enters linearly. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

open Real

structure Iteration (Ω : Type) where
  t : ℕ → ℝ
  pos : ∀ i, 0 ≤ t i
  sum : Summable t
  u : Ω → ℕ → H → H
  B : Ω → ℕ → H → FrameMap
  A : Ω → ℕ → H → FrameMap
  based : ∀ o i, u o i 1 = 1
  frame : ∀ o i, Frame (u o i) (B o i)
  K : ℝ
  bi : ∀ o i, Bi e (u o i) K
  smooth : ∀ o i, Field (A o i)
  jets : ∀ m : ℕ, ∃ a : ℝ, 1 ≤ a ∧ ∀ o i, Jets m a (A o i)
  start : ∀ o x, B o 0 x = ContinuousLinearMap.id ℝ _
  step : ∀ o i x, B o (i+1) x = B o i x +
    t i • (A o i (u o i x)).comp (B o i x)

namespace Iteration
variable {Ω : Type} (P : Iteration Ω)

noncomputable def response (o : Ω) (i : ℕ) := P.A o i ∘ P.u o i

theorem field (o : Ω) (i : ℕ) : Field (P.response o i) :=
  (P.smooth o i).comp (P.frame o i).smooth

theorem next {m i : ℕ} {a b : ℝ} {o : Ω} (h : Jets m a (P.response o i))
    (j : Jets m b (P.B o i)) :
    Jets m (b * exp (2^m * a * P.t i)) (P.B o (i+1)) := by
  have hf := P.field o i
  have hg := (P.frame o i).field
  have hc := (hf.bilinear hg (ContinuousLinearMap.compL ℝ V V V))
  have hd := (h.bilinear hf hg j contracted).smul hc (P.t i)
  rw [funext (P.step o i)]
  refine (j.add hg (hc.smul _) hd).mono ?_
  rw [abs_of_nonneg (P.pos i)]
  exact le_trans (le_of_eq (by ring : _ = b * (2^m * a * P.t i + 1)))
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) j.nonneg)

theorem propagate {m : ℕ} {a : ℝ} (ha : 1 ≤ a) (h : ∀ o i, Jets m a (P.response o i)) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ o i, Jets m b (P.B o i) := by
  have hp := zero_le_one.trans ha
  have ht : 0 ≤ ∑' i, P.t i := tsum_nonneg P.pos
  refine ⟨exp (2^m * a * ∑' i, P.t i),one_le_exp (by positivity),fun o i => ?_⟩
  have bound : Jets m (exp (2^m * a * ∑ j ∈ Finset.range i, P.t j)) (P.B o i) := by
    induction i with
    | zero =>
      rw [funext (P.start o)]
      exact Jets.const _ (by simp)
    | succ i ih =>
      rw [Finset.sum_range_succ,mul_add,exp_add]
      exact P.next (h _ _) ih
  exact bound.mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (P.sum.sum_le_tsum _ (fun j _ => P.pos j)) (by positivity)))

end Iteration


end QINilpotent.PaperI.Examples.Heis
