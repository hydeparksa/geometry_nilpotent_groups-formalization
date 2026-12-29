module

public import QINilpotent.PaperI.MotionRay.Dyadic

/-! Join the direct and reciprocal scales and keep the moment constants polynomial. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {v f : ℝ → ℝ≥0∞ → ℝ} {a : ℝ}

def LinearStart (v : ℝ → ℝ≥0∞ → ℝ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → ∀ᶠ t : ℝ in 𝓝[>] 0, v t p ≤ K p * t

def Whole (a : ℝ) (v : ℝ → ℝ≥0∞ → ℝ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ t : ℝ, 0 < t → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → v t p ≤ K p * t^a

theorem Whole.join (hx : Cost a f) (hy : Cost (-a) (fun r : ℝ => f r⁻¹)) : Whole a f := by
  obtain ⟨K,hK,b⟩ := hx
  obtain ⟨L,hL,c⟩ := hy
  refine ⟨_,hK.add hL,fun t ht p hp he => ?_⟩
  rw [add_mul]
  rcases le_total 1 t with h | h
  · exact (b _ h _ hp he).trans (le_add_of_nonneg_right (mul_nonneg (hL.nonneg _) (by positivity)))
  · have hh := c t⁻¹ (one_le_inv₀ ht |>.mpr h) p hp he
    dsimp only at hh
    rw [inv_inv,Real.inv_rpow ht.le,Real.rpow_neg ht.le,inv_inv] at hh
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg (hK.nonneg _) (by positivity)))

theorem Whole.cost (h : Whole a f) : Cost a f := by
  obtain ⟨K,hK,hh⟩ := h
  exact ⟨K,hK,fun r hr => hh _ (by linarith)⟩

theorem Whole.inverse (h : Whole a f) : Cost (-a) (fun r : ℝ => f r⁻¹) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,fun r hr p hp ht => ?_⟩
  have hr' : 0 < r := by linarith
  rw [Real.rpow_neg hr'.le,← Real.inv_rpow hr'.le]
  exact hh _ (by positivity) p hp ht

end QINilpotent.PaperI.Scaling
