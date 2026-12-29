module

public import QINilpotent.PaperI.PowerCost.Reparametrise

/-! Summing the defect of homogeneity from infinity with the exact geometric constant. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ → ℝ≥0∞ → ℝ} {a b h k : ℝ}

def Little (f : ℝ → ℝ≥0∞ → ℝ) :=
  ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → Tendsto (fun r : ℝ => f r p / r) atTop (𝓝 0)

theorem telescope_ratio {v : ℝ → ℝ} {K q : ℝ} (hq : 1 < q) (hk : 0 ≤ K)
    (lim : Tendsto (fun r : ℝ => v r / r) atTop (𝓝 0))
    (step : ∀ r : ℝ, 1 ≤ r → q * v r - v (q*r) ≤ (q - q^a) * K * r^a)
    (r : ℝ) (hr : 1 ≤ r) : v r ≤ K * r^a := by
  let d (s : ℝ) := v s - K * s^a
  have grow (s : ℝ) (hs : 1 ≤ s) : d s / s ≤ d (q*s) / (q*s) := by
    have hq' : 0 < q := by linarith
    have hs' : 0 < s := by linarith
    rw [div_le_div_iff₀ hs' (mul_pos hq' hs'),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    unfold d
    rw [Real.mul_rpow hq'.le hs'.le]
    linarith [step s hs]
  have aux (n : ℕ) : d r / r ≤ d (q^n*r) / (q^n*r) := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.trans (grow _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq.le) hr))
  have hr' : 0 < r := by linarith
  have ht := lim.comp ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hr')
  have hh : d r / r ≤ 0 := by
    apply ge_of_tendsto' ht
    intro n
    refine (aux n).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact sub_le_self _ (mul_nonneg hk (by positivity))
  rw [div_le_iff₀ hr',zero_mul] at hh
  exact sub_nonpos.mp hh

theorem Little.gain {q : ℝ} (hf : Little f) (hq : 1 < q)
    (close : CloseAt 1 (fun r p => q * f r p) (fun r => f (q*r))) : Below 1 f := by
  obtain ⟨a,ha,K,hK,b⟩ := close
  have hg : 0 < q - q^a := sub_pos.mpr (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq ha)
  have hc := hK.scale (inv_nonneg.mpr hg.le)
  refine ⟨a,ha,_,hc,fun r hr p hp ht =>
    telescope_ratio hq (hc.nonneg p) (hf p hp ht) ?_ r hr⟩
  intro s hs
  rw [mul_inv_cancel_left₀ hg.ne']
  exact (le_abs_self _).trans (b s hs p hp ht)

end QINilpotent.PaperI.Scaling
