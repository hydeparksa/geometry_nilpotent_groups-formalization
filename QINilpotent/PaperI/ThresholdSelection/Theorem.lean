module

public import QINilpotent.PaperI.ThresholdSelection.Cap

/-! Paper I §20, eq:heisselect. The estimates hold simultaneously on every physical radius and for all shortenings of the selected steps. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

open Real
variable {w : ℝ → ℝ} {l : ℝ} (hw : Envelope w) (hl : 1 < l)
variable {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ allowance w l i)

noncomputable def cost (l : ℝ) (a : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  √(a i / l^i) * min (l^i) r

noncomputable def constant (l : ℝ) := 4 * (1 - fourth l)⁻¹

include hl

theorem constant_pos : 0 < constant l :=
  mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr (fourth_lt hl)))

include hw ha

theorem discrete (k : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, cost l a (l^k) i ≤ constant l * min (w (l^k)) (√(l^k)) := by
  let d := cap w l
  let ρ := fourth l
  have hh := mul_le_mul_of_nonneg_right
    (upper (fourth_pos hl) (fourth_lt hl) (small hw hl) (slow hw hl) k s)
    (sqrt_nonneg (l^k))
  rw [Finset.sum_mul,mul_comm (cap _ _ _),mul_assoc,cap_eq hl] at hh
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hh
  have hn := (kept_bounds (small hw hl) ρ i).1
  have he : √(a i) ≤ kept ρ d i := (sqrt_le_iff).mpr ⟨hn,(ha i).2⟩
  rw [cost,cost_eq hl (ha i).1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (sqrt_nonneg _)

theorem all_radii {r : ℝ} (hr : 1 ≤ r) (s : Finset ℕ) :
    ∑ i ∈ s, cost l a r i ≤ constant l * l * min (w r) (√r) := by
  have hp := zero_lt_one.trans hl
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ((cover hl).symm ▸ (show r ∈ Ici 1 from hr))
  have le : l^(k+1) ≤ l*r := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hk.1 hp.le
  have hh : ∑ i ∈ s, cost l a r i ≤ ∑ i ∈ s, cost l a (l^(k+1)) i :=
    Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (min_le_min_left _ hk.2.le)
      (sqrt_nonneg _)
  rw [mul_assoc]
  refine hh.trans ((discrete hw hl ha _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (constant_pos hl).le))
  rw [mul_min_of_nonneg _ _ hp.le]
  refine min_le_min ((hw.le (one_le_pow₀ hl.le) le).trans (hw.scale hr hl.le)) ?_
  have hs : √l ≤ l := sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  apply (sqrt_le_sqrt le).trans
  rw [sqrt_mul hp.le]
  exact mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)

theorem estimate {r : ℝ} (hr : 1 ≤ r) :
    Summable (cost l a r) ∧ ∑' i, cost l a r i ≤ constant l * l * min (w r) (√r) := by
  have hp := zero_lt_one.trans hl
  have nn : 0 ≤ cost l a r :=
    fun i => mul_nonneg (sqrt_nonneg _) (le_min (by positivity) (zero_le_one.trans hr))
  exact ⟨summable_of_sum_le nn (all_radii hw hl ha hr),
    Real.tsum_le_of_sum_le nn (all_radii hw hl ha hr)⟩

end Selection

end Threshold

end QINilpotent.PaperI
