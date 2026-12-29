module

public import QINilpotent.PaperI.PowerContinuation.Fit

/-! Finite continuation to the last list. The increment of the parameter can be fixed once the first positive parameter is known. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {θ : ℝ}

theorem steps_to_one {Q : ℝ → Prop} (ht : θ ∈ Ioc (0:ℝ) 1) (start : Q θ)
    (step : ∀ t s ε, t ∈ Ioc (0:ℝ) 1 → s ∈ Ioc (0:ℝ) 1 → 0 < ε → 4*ε < s →
      t ≤ s → s ≤ t+ε → Q t → Q s) : Q 1 := by
  let ε := θ/8
  have he : 0 < ε := by unfold ε; linarith [ht.1]
  have h (n : ℕ) (s : ℝ) (hs : s ∈ Icc θ 1) (bound : s ≤ θ + n*ε) : Q s := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero,zero_mul,add_zero] at bound
      rwa [le_antisymm bound hs.1]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at bound
      let t := max θ (s-ε)
      have lo : θ ≤ t := le_max_left _ _
      have hi : t ≤ s := max_le hs.1 (by linarith)
      have old : t ≤ θ + n*ε := max_le (le_add_of_nonneg_right (by positivity)) (by linarith)
      exact step t s ε ⟨ht.1.trans_le lo,hi.trans hs.2⟩ ⟨ht.1.trans_le hs.1,hs.2⟩
        he (by unfold ε; linarith [ht.1,hs.1]) hi (by linarith [show s-ε ≤ t from le_max_right _ _])
        (ih _ ⟨lo,hi.trans hs.2⟩ old)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-θ)/ε)
  exact h n _ ⟨ht.2,le_rfl⟩ (by linarith [(div_lt_iff₀ he).mp hn])

end QINilpotent.PaperI.Powers
