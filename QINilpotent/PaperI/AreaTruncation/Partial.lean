module

public import QINilpotent.PaperI.AreaTruncation.Absolute

/-! A dyadically normalised partial sum is a contracting recurrence. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {x y : Hilbert μ} {p q : ℕ → Hilbert μ}

noncomputable def prefixSum (p : ℕ → Hilbert μ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), p j
noncomputable def twice (p : ℕ → Hilbert μ) (n : ℕ) := ((2^n:ℝ)^2)⁻¹ • p n

theorem prefix_zero (p : ℕ → Hilbert μ) : prefixSum p 0 = p 0 := by
  simp [prefixSum]

theorem prefix_succ (p : ℕ → Hilbert μ) (n : ℕ) : prefixSum p (n+1) = prefixSum p n + p (n+1) :=
  Finset.sum_range_succ p (n+1)

theorem prefix_jump (p : ℕ → Hilbert μ) (n : ℕ) : prefixSum (jump p) n = p n := by
  induction n with
  | zero => rw [prefix_zero,jump,delay_zero,sub_zero]
  | succ n ih => rw [prefix_succ,ih,jump,delay_succ,add_sub_cancel]

theorem prefix_square (hp : Squares (twice p)) : Squares (twice (prefixSum p)) := by
  apply Squares.recurrence (q := (4 : ℝ)⁻¹) (by norm_num) (by norm_num) hp
  · rw [twice,prefix_zero,twice]
  intro n
  simp only [twice,prefix_succ,pow_succ (2:ℝ) n,mul_pow,mul_inv_rev,smul_add,smul_smul]
  norm_num
  abel

theorem prefix_product (hp : Squares (lower p)) (hq : Squares (lower q))
    (p₁ : ∀ n, All (p n)) (q₁ : ∀ n, All (q n)) :
    Squares (twice (prefixSum (fun n => product (p n) (q n)))) := by
  apply prefix_square
  unfold twice
  simpa only [lower,product_lower (p₁ _) (q₁ _)] using hp.product hq

end QINilpotent.PaperI.Areas
