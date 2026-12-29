module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Cotlar–Stein, the two adjacent pairings. When B is the
last letter of a word XB, carry the product of the two norms
‖X‖ and ‖XB‖. Appending a letter C costs at most ‖BC‖ in
this product. The square root implements the geometric mean. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {ι A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    {T : ι → A} {b : ι → ι → ℝ} {M d : ℝ}

structure PairBound (T : ι → A) (b : ι → ι → ℝ) (M : ℝ) : Prop where
  one_le : 1 ≤ M
  nonneg : ∀ i j, 0 ≤ b i j
  sum : ∀ i (s : Finset ι), ∑ j ∈ s, b i j ≤ M
  first : ∀ i j, ‖T i * star (T j)‖ ≤ (b i j)^2
  second : ∀ i j, ‖star (T i) * T j‖ ≤ (b i j)^2

namespace PairBound

theorem single (h : PairBound T b M) (i : ι) : ‖T i‖ ≤ M^2 := by
  have bi : b i i ≤ M := by simpa using h.sum i {i}
  have x : ‖T i‖^2 ≤ (b i i)^2 := by
    rw [CStarRing.norm_sq]
    exact h.second i i
  exact ((le_of_sq_le_sq x (h.nonneg i i)).trans bi).trans (le_self_pow₀ h.one_le (by decide))

omit [StarRing A] [CStarRing A] in
theorem append {X B C : A} {t : ℝ}
    (h : ‖X‖ * ‖X * B‖ ≤ d^2) (k : ‖B * C‖ ≤ t^2) :
    ‖X * B‖ * ‖X * B * C‖ ≤ (d*t)^2 := by
  calc
    _ ≤ ‖X * B‖ * (‖X‖ * t^2) := by
      rw [mul_assoc X]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left k (norm_nonneg _))) (norm_nonneg _)
    _ = ‖X‖ * ‖X * B‖ * t^2 := by ring
    _ ≤ d^2 * t^2 := mul_le_mul_of_nonneg_right h (sq_nonneg t)
    _ = _ := (mul_pow _ _ _).symm

omit [StarRing A] [CStarRing A] in
theorem finish {X B : A} (h : ‖X‖ * ‖X * B‖ ≤ d^2) (hd : 0 ≤ d)
    (k : ‖B‖ ≤ M^2) (hm : 0 ≤ M) : ‖X * B‖ ≤ d*M := by
  apply le_of_sq_le_sq _ (mul_nonneg hd hm)
  calc
    _ ≤ (‖X‖ * M^2) * ‖X * B‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left k (norm_nonneg _))) (norm_nonneg _)
    _ = ‖X‖ * ‖X * B‖ * M^2 := by ring
    _ ≤ d^2 * M^2 := mul_le_mul_of_nonneg_right h (sq_nonneg M)
    _ = _ := (mul_pow _ _ _).symm

end PairBound
end QINilpotent.PaperII
