module

public import QINilpotent.PaperII.LastCut.Maximum

/-! At the second cut precisely the last integral loss of the largest degree can become neutral. -/
@[expose] public section
namespace QINilpotent.PaperII.LastCut
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass

variable {n j k : ℕ}

theorem first_iff : 0 < amount 2 j k ↔ k ≤ 2*j+1 := by
  rw [amount,sub_pos]
  norm_cast
  omega

theorem difference (n j k : ℕ) :
    amount (cut n) j k = amount 2 j k - ((j:ℝ)+1) / ((n:ℝ)+1) := by
  unfold amount cut
  push_cast
  ring

theorem back (h : 0 ≤ amount (cut n) j k) : 0 < amount 2 j k := by
  rw [difference] at h
  exact lt_of_lt_of_le (by positivity) (sub_nonneg.mp h)

theorem forward (le : j ≤ n) (h : 0 < amount 2 j k) :
    0 ≤ amount (cut n) j k ∧ (amount (cut n) j k = 0 → j = n ∧ k = 2*n+1) := by
  have q : 0 < (n:ℝ)+1 := by positivity
  have p : ((j:ℝ)+1) / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ q).mpr (by
    rw [one_mul]; exact add_le_add_left (by exact_mod_cast le) _)
  have f : (k:ℝ) ≤ 2*(j:ℝ)+1 := by exact_mod_cast first_iff.mp h
  rw [difference]
  have u : 1 ≤ amount 2 j k := by
    unfold amount
    push_cast
    linarith
  refine ⟨sub_nonneg.mpr (p.trans u),fun z => ?_⟩
  have eq := le_antisymm p (by linarith)
  have e := (div_eq_iff q.ne').mp eq
  rw [one_mul] at e
  have je : j = n := by exact_mod_cast (add_right_cancel e)
  subst j
  refine ⟨rfl,?_⟩
  have w : amount 2 n k = 1 := by linarith
  unfold amount at w
  push_cast at w
  exact_mod_cast (show (k:ℝ) = 2*(n:ℝ)+1 by linarith)

theorem last_zero (n : ℕ) : amount (cut n) n (2*n+1) = 0 := by
  rw [difference,div_self (by positivity)]
  unfold amount
  push_cast
  ring

end QINilpotent.PaperII.LastCut
