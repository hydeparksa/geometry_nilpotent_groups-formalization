module

public import QINilpotent.PaperII.Energy.Restrictions

/-! The last iteration in red:energy, with squared energies.
The estimate at a smaller scale improves a bound on the whole
tail of the function r ↦ r² E(r). -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

theorem vanish_on_tail {E : ℝ → ℝ} {A C θ δ : ℝ}
    (hn : ∀ r, 0 ≤ E r) (ha : ∀ r, 0 < r → r^2 * E r ≤ A)
    (hc : 0 ≤ C) (ht : 0 < θ) (ht' : θ ≤ 1) (hs : θ^2*C < 1) (hd : 0 < δ)
    (improve : ∀ r, 0 < r → E r < δ → E (r*θ) ≤ C * E r) :
    ∀ᶠ r in atTop, E r = 0 := by
  have htend : Tendsto (fun r : ℝ => A / r^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (htend.eventually (gt_mem_nhds hd)))
  have iter (n : ℕ) (r : ℝ) (hr : R ≤ r) : r^2 * E r ≤ (θ^2*C)^n * A := by
    induction n generalizing r with
    | zero => simpa using ha r (hR r hr).1
    | succ n ih =>
      have pos := (hR r hr).1
      have h : R ≤ r/θ := hr.trans (le_div_self pos.le ht ht')
      have p := (hR _ h).1
      have small : E (r/θ) < δ :=
        lt_of_le_of_lt ((le_div_iff₀' (by positivity : 0 < (r/θ)^2)).2 (ha _ p)) (hR _ h).2
      have step := improve _ p small
      rw [div_mul_cancel₀ _ ht.ne'] at step
      calc
        _ ≤ r^2 * (C * E (r/θ)) := by gcongr
        _ = (θ^2*C)*((r/θ)^2 * E (r/θ)) := by field_simp
        _ ≤ (θ^2*C)*((θ^2*C)^n * A) := mul_le_mul_of_nonneg_left (ih _ h) (by positivity)
        _ = _ := by rw [pow_succ' (θ^2*C),← mul_assoc (θ^2*C)]
  filter_upwards [eventually_ge_atTop R] with r hr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs).mul_const A
  rw [zero_mul] at h
  have z := ge_of_tendsto h (Eventually.of_forall fun n => iter n r hr)
  exact le_antisymm (nonpos_of_mul_nonpos_right z (pow_pos (hR r hr).1 2)) (hn _)

end QINilpotent.PaperII.Energy
