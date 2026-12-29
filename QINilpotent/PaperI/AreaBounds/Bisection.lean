module

public import QINilpotent.PaperI.AreaBounds.Cocycle

/-! Bisection above the linear exponent. The strict inequality absorbs logarithmic losses. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

def Midpoint (U : Flow μ) (A : ℝ → Hilbert μ) (d : ℝ) (K : ℝ≥0∞ → ℝ) :=
  ∀ t : ℝ, 1 ≤ t →
    Bound (fun p => K p * t^d) (A t - A (t/2) - U.T (t/2) (A (t/2)))

theorem dyadic_bisection (hd : 1 < d) (hK : Allowance K)
    (base : ∀ t ∈ Icc (0:ℝ) 1, Bound K (A t)) (step : Midpoint U A d K)
    {C : ℝ} (hc : 1 ≤ C) (he : 2*C+2^d ≤ C*2^d)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2^n)) :
    Bound (fun p => C*K p*(2^n:ℝ)^d) (A t) := by
  have hd' : 0 ≤ d := by linarith
  have hc' : 0 ≤ C := by linarith
  induction n generalizing t with
  | zero =>
    simp only [pow_zero,Real.one_rpow,mul_one] at ht ⊢
    exact (base t ht).mono fun p => le_mul_of_one_le_left (hK.nonneg p) hc
  | succ n ih =>
    rw [pow_succ] at ht
    rcases le_total t (2^n:ℝ) with h | h
    · exact (ih t ⟨ht.1,h⟩).mono fun p =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hd') (mul_nonneg hc' (hK.nonneg _))
    have ht' := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans h
    have hm := ih (t/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hb := ((step t ht').add (U.bound (t/2) hm)).add hm
    rw [sub_add_cancel,sub_add_cancel] at hb
    refine hb.mono fun p => ?_
    have hi := mul_le_mul_of_nonneg_left he
      (mul_nonneg (hK.nonneg p) (Real.rpow_nonneg (by positivity : 0 ≤ (2^n:ℝ)) d))
    have hh := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 hd') (hK.nonneg p)
    rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num)]
    rw [Real.mul_rpow (by positivity) (by norm_num)] at hh
    linarith

end QINilpotent.PaperI.Areas
