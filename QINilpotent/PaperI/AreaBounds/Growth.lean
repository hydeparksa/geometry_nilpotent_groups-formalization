module

public import QINilpotent.PaperI.AreaBounds.Bisection

/-! Physical growth on all subintervals from a bound on the defect at midpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

def ArmCost (d : ℝ) (A : ℝ → Hilbert μ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ R : ℝ, 1 ≤ R → ∀ t ∈ Icc (0:ℝ) R, Bound (fun p => K p * R^d) (A t)

theorem bisection (hd : 1 < d) (hK : Allowance K)
    (base : ∀ t ∈ Icc (0:ℝ) 1, Bound K (A t)) (step : Midpoint U A d K) :
    ArmCost d A := by
  let C := (2:ℝ)^d/(2^d-2)
  have he : 2 < (2:ℝ)^d := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hd
  have hp := sub_pos.mpr he
  have hc : 1 ≤ C := (le_div_iff₀ hp).mpr (by linarith)
  have hh : 2*C+2^d ≤ C*2^d := by
    have hh : C * ((2:ℝ)^d-2) = 2^d := div_mul_cancel₀ _ hp.ne'
    linarith
  have hc' : 0 ≤ C := by linarith
  refine ⟨_, hK.scale (mul_nonneg hc' (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) d)),
    fun R hR t ht => ?_⟩
  obtain ⟨n,hn,hs⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ) < 2)
  refine (dyadic_bisection hd hK base step hc hh (n+1) t
    ⟨ht.1,ht.2.trans hs.le⟩).mono fun p => ?_
  have hi := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right hn (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ d by linarith))
    (mul_nonneg hc' (hK.nonneg p))
  rw [Real.mul_rpow (by linarith : 0 ≤ R) (by norm_num)] at hi
  rw [pow_succ]
  exact hi.trans_eq (by ring)

theorem ArmCost.integrable (h : ArmCost d A) (ha : AEStronglyMeasurable A volume)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable A volume 0 t := by
  obtain ⟨J,_,hj⟩ := h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact IntegrableOn.of_bound (by simp) ha.restrict (J 2 * (max 1 t)^d)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      (hj _ (le_max_left 1 t) s ⟨hs.1.le,hs.2.trans (le_max_right _ _)⟩).norm)

end QINilpotent.PaperI.Areas
