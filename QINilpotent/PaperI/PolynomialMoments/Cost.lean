module

public import QINilpotent.PaperI.OrdinaryLayers.Ambient

/-! The convention on polynomial dependence of constants on the moment exponent, eq:poly. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ≥0∞ → ℝ} {a : ℝ}

def PolynomialCost (f : ℝ≥0∞ → ℝ) :=
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → f p ≤ C * (1+p.toReal)^m

namespace PolynomialCost

theorem mono (hf : PolynomialCost f)
    (h : ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → g p ≤ f p) : PolynomialCost g := by
  obtain ⟨C,m,hC,b⟩ := hf
  exact ⟨C,m,hC,fun p hp ht => (h _ hp ht).trans (b _ hp ht)⟩

theorem const (a : ℝ) : PolynomialCost (fun _ => a) :=
  ⟨|a|,0,abs_nonneg _,fun _ _ _ => by simpa using le_abs_self a⟩

theorem add (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun p => f p + g p) := by
  obtain ⟨C,m,hC,b⟩ := hf
  obtain ⟨D,n,hD,c⟩ := hg
  refine ⟨C+D,m+n,add_nonneg hC hD,fun p hp ht => ?_⟩
  have hh : 1 ≤ 1 + p.toReal := le_add_of_nonneg_right ENNReal.toReal_nonneg
  rw [add_mul]
  exact add_le_add ((b _ hp ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (Nat.le_add_right _ _)) hC)) ((c _ hp ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (Nat.le_add_left _ _)) hD))

theorem scale (hf : PolynomialCost f) (ha : 0 ≤ a) :
    PolynomialCost (fun p => a * f p) := by
  obtain ⟨C,m,hC,b⟩ := hf
  exact ⟨a*C,m,mul_nonneg ha hC,fun p hp ht => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b p hp ht) ha⟩

end PolynomialCost

end QINilpotent.PaperI.Scaling
