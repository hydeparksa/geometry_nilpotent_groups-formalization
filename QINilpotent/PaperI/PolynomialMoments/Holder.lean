module

public import QINilpotent.PaperI.PolynomialMoments.Cost

/-! Hölder only doubles the input exponents, preserving polynomial dependence. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ≥0∞ → ℝ} {a : ℝ}

namespace PolynomialCost

theorem mul (hf : PolynomialCost f) (hg : PolynomialCost g) (h : ∀ p, 0 ≤ g p) :
    PolynomialCost (fun p => f p * g p) := by
  obtain ⟨C,m,hC,b⟩ := hf
  obtain ⟨D,n,hD,c⟩ := hg
  refine ⟨C*D,m+n,mul_nonneg hC hD,fun p hp ht => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (b _ hp ht) (c _ hp ht) (h _) (by positivity)

theorem double (hf : PolynomialCost f) : PolynomialCost (fun p => f (2*p)) := by
  obtain ⟨C,m,hC,b⟩ := hf
  refine ⟨C * 2^m,m,by positivity,fun p hp ht => ?_⟩
  have hh : 2 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
  apply (b _ hh (finite_twice ht)).trans
  rw [mul_assoc,← mul_pow,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC

theorem maximum (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun p => max (f p) (g p)) := by
  obtain ⟨C,m,hC,b⟩ := hf
  obtain ⟨D,n,hD,c⟩ := hg
  have u : PolynomialCost (fun p => C * (1+p.toReal)^m) := ⟨_,_,hC,fun _ _ _ => le_rfl⟩
  have v : PolynomialCost (fun p => D * (1+p.toReal)^n) := ⟨_,_,hD,fun _ _ _ => le_rfl⟩
  exact (u.add v).mono fun p hp ht => max_le ((b _ hp ht).trans (le_add_of_nonneg_right
    (by positivity))) ((c _ hp ht).trans (le_add_of_nonneg_left (by positivity)))

end PolynomialCost

end QINilpotent.PaperI.Scaling
