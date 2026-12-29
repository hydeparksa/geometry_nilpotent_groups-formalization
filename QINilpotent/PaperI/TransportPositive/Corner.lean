module

public import QINilpotent.PaperI.TransportForms.Action
public import QINilpotent.PaperI.TraceRows.Result

/-! Isolating the last nonzero coefficient in a differentiated trace. Paths reaching the upper right corner all have the same sign. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

theorem last_coefficient {k : ℕ} (f : ℕ → ℕ → ℕ → ℝ)
    (step : ∀ i j n, f i j (n+1) = f (i+1) j n + f i (j+1) n)
    (vanish : ∀ i j n, k < i ∨ k < j → f i j n = 0)
    (v : f 0 0 (2*k) = 0) : f k k 0 = 0 := by
  have coeff (n i j : ℕ) (e : i + j + n = 2*k) :
      ∃ c : ℝ, 0 ≤ c ∧ (i ≤ k → j ≤ k → 0 < c) ∧ f i j n = c * f k k 0 := by
    induction n generalizing i j with
    | zero =>
      by_cases h : k < i ∨ k < j
      · exact ⟨0,le_rfl,fun _ _ => by omega,by rw [zero_mul,vanish i j 0 h]⟩
      obtain rfl : i = k := by omega
      obtain rfl : j = i := by omega
      exact ⟨1,zero_le_one,fun _ _ => zero_lt_one,by rw [one_mul]⟩
    | succ n ih =>
      obtain ⟨a,ha,pa,ea⟩ := ih (i+1) j (by omega)
      obtain ⟨b,hb,pb,eb⟩ := ih i (j+1) (by omega)
      refine ⟨a+b,add_nonneg ha hb,fun hi hj => ?_,by rw [step,ea,eb,add_mul]⟩
      by_cases l : i < k
      · exact add_pos_of_pos_of_nonneg (pa l hj) hb
      exact add_pos_of_nonneg_of_pos ha (pb hi (by omega))
  obtain ⟨a,_,pa,ea⟩ := coeff (2*k) 0 0 (by omega)
  exact (mul_eq_zero.mp (ea.symm.trans v)).resolve_left (pa (by omega) (by omega)).ne'

end QINilpotent.PaperI.Transport
