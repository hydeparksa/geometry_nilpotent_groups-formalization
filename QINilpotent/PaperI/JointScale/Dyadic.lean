module

public import QINilpotent.PaperI.JointScale.Triples
public import QINilpotent.PaperI.JointScale.Segment
public import QINilpotent.PaperI.ScaleDyadic.Scale

/-! Transfer the signed segment bounds to every dyadic length. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {X : L} {u d : ℕ → Hilbert μ}
    (P : Spatial S) (strong : S.Strong) {M : ℝ}

def Ray (e : ExpChart G L) (w : G → ℝ≥0∞ → ℝ) (X : L) :=
  ∀ M : ℝ, 0 ≤ M → ∃ A, ScaleCost A ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ M * radius n →
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w (e.exp (t • X)) p ≤ (2:ℝ)^((n:ℝ)/3) * A n p

theorem radius_upper (n : ℕ) : radius n ≤ 4 * (2^(n/3):ℝ)^3 := by
  rw [radius_eq,show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem radius_lower (n : ℕ) : (2^(n/3):ℝ) ≤ (2:ℝ)^((n:ℝ)/3) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (show n / 3 * 3 ≤ n by omega)

include P strong in
theorem ray_of_window [IsProbabilityMeasure μ] (h : ReturnWindow e S X 3 1 (α X) u d) :
    Ray e (fun g p => size p (Scalar.integral e S α g)) X := by
  intro M hM
  obtain ⟨A,hA,hb⟩ := ray_scale P strong h (mul_nonneg hM (by norm_num : (0:ℝ) ≤ 4))
  refine ⟨_,hA.triples,fun n t ht p hp he => ?_⟩
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (radius_upper n) hM)
  rw [← mul_assoc] at ht'
  exact (hb _ t ht' p hp he).trans
    (mul_le_mul_of_nonneg_right (radius_lower n) (hA.nonneg _ _))

end QINilpotent.PaperI.OneThird
