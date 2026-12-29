module

public import QINilpotent.PaperI.Families.Scale
public import QINilpotent.PaperI.ChangeMarking.Increment

/-! Costs at a real scale, uniform with polynomial dependence on the moment exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ → ℝ≥0∞ → ℝ} {a b h k : ℝ}

structure Allowance (K : ℝ≥0∞ → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ K p
  cost : PolynomialCost K

def Cost (h : ℝ) (f : ℝ → ℝ≥0∞ → ℝ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ r : ℝ, 1 ≤ r → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → f r p ≤ K p * r ^ h

def Below (h : ℝ) (f : ℝ → ℝ≥0∞ → ℝ) := ∃ a : ℝ, a < h ∧ Cost a f

namespace Allowance
variable {K L : ℝ≥0∞ → ℝ}

theorem const (a : ℝ) (ha : 0 ≤ a) : Allowance (fun _ => a) :=
  ⟨fun _ => ha,.const a⟩

theorem add (h : Allowance K) (l : Allowance L) : Allowance (fun p => K p + L p) :=
  ⟨fun p => add_nonneg (h.nonneg p) (l.nonneg p),h.cost.add l.cost⟩

theorem scale (h : Allowance K) (ha : 0 ≤ a) : Allowance (fun p => a * K p) :=
  ⟨fun p => mul_nonneg ha (h.nonneg p),h.cost.scale ha⟩

end Allowance

namespace Cost

theorem zero (h : ℝ) : Cost h (fun _ _ => 0) :=
  ⟨_,.const 0 le_rfl,fun _ _ _ _ _ => by simp⟩

theorem mono (hf : Cost a f)
    (he : ∀ r : ℝ, 1 ≤ r → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → g r p ≤ f r p) :
    Cost a g := by
  obtain ⟨K,hK,b⟩ := hf
  exact ⟨K,hK,fun r hr p hp ht => (he r hr p hp ht).trans (b r hr p hp ht)⟩

theorem raise (hf : Cost a f) (hab : a ≤ b) : Cost b f := by
  obtain ⟨K,hK,hf⟩ := hf
  exact ⟨K,hK,fun r hr p hp ht => (hf r hr p hp ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr hab) (hK.nonneg p))⟩

theorem add (hf : Cost a f) (hg : Cost a g) : Cost a (fun r p => f r p + g r p) := by
  obtain ⟨K,hK,b⟩ := hf
  obtain ⟨L,hL,c⟩ := hg
  refine ⟨_,hK.add hL,fun r hr p hp ht => ?_⟩
  rw [add_mul]
  exact add_le_add (b r hr p hp ht) (c r hr p hp ht)

theorem scale (hf : Cost a f) (hb : 0 ≤ b) : Cost a (fun r p => b * f r p) := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨_,hK.scale hb,fun r hr p hp ht => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf r hr p hp ht) hb

theorem power (hf : Cost a f) (b : ℝ) : Cost (a+b) (fun r p => r ^ b * f r p) := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨K,hK,fun r hr p hp ht => ?_⟩
  have hr' : 0 < r := by linarith
  rw [Real.rpow_add hr',← mul_assoc,mul_comm _ (r ^ b)]
  exact mul_le_mul_of_nonneg_left (hf r hr p hp ht) (by positivity)

theorem below (hf : Cost a f) (ha : a < h) : Below h f := ⟨_,ha,hf⟩

end Cost

end QINilpotent.PaperI.Scaling
