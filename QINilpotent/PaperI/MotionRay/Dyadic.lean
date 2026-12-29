module

public import QINilpotent.PaperI.SecondMotion.Gain

/-! Propagate a bound near zero by doubling, paying a superlinear error. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {v : ℝ → ℝ} {a K L : ℝ}

theorem doubling_estimate (hL : 0 ≤ L)
    (start : ∀ᶠ t : ℝ in 𝓝[>] 0, v t ≤ K*t)
    (step : ∀ t : ℝ, 0 < t → v (2*t) ≤ 2*v t + (2^a-2)*L*t^a)
    (t : ℝ) (ht : 0 < t) : v t ≤ K*t + L*t^a := by
  let R (s : ℝ) := v s ≤ K*s + L*s^a
  have grow (s : ℝ) (hs : 0 < s) (h : R s) : R (2*s) := by
    unfold R at *
    rw [Real.mul_rpow (by norm_num) hs.le]
    linarith [step s hs]
  have aux (n : ℕ) : R (dy n*t) → R t := by
    induction n with
    | zero => simp [dy,radius]
    | succ n ih =>
      intro h
      apply ih
      have hh := grow _ (mul_pos (dy_pos _) ht) h
      rwa [dy_step,show 2*(1/2*dy n*t) = dy n*t by ring] at hh
  have tend : Tendsto (fun n => dy n*t) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [zero_mul] using dy_small.mul_const t
    · exact Eventually.of_forall fun _ => mul_pos (dy_pos _) ht
  obtain ⟨n,hn⟩ := (tend.eventually start).exists
  exact aux n (hn.trans (le_add_of_nonneg_right
    (mul_nonneg hL (Real.rpow_nonneg (mul_pos (dy_pos _) ht).le _))))

end QINilpotent.PaperI.Scaling
