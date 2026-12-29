module

public import QINilpotent.PaperI.CycleParts.Exchange

/-! Smoothing at radius eight to the power n, with simultaneous second and fourth moment control. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable {R : FourthAction S} {X : Set L} {α : L →ₗ[ℝ] Fourth μ}

structure Window (R : FourthAction S) (e : ExpChart G L) (α : L →ₗ[ℝ] Fourth μ) (X : Set L) where
  u : ℕ → Fourth μ
  d : ℕ → L →ₗ[ℝ] Fourth μ
  graph : ∀ n, R.Graph e (u n) (d n)
  centred : ∀ n, embed (u n) ∈ (Space.fixed S ⊤).Wᗮ
  A : ℕ → ℝ
  B : ℕ → ℝ
  sq : Summable (fun n => (A n)^2)
  fourth : Summable (fun n => (B n)^4)
  size₂ : ∀ n, ‖embed (u n)‖ ≤ 2^n * A n
  size₄ : ∀ n, ‖u n‖ ≤ 2^n * B n
  rem₂ : ∀ n v, v ∈ X → ‖embed ((α - d n) v)‖ ≤ A n / (2^n)^2
  rem₄ : ∀ n v, v ∈ X → ‖(α - d n) v‖ ≤ B n / (2^n)^2

namespace Window
variable (W : Window R e α X)
omit [IsTopologicalGroup G]

theorem A_nonneg (n : ℕ) : 0 ≤ W.A n :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (W.size₂ n)) (by positivity)

theorem B_nonneg (n : ℕ) : 0 ≤ W.B n :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (W.size₄ n)) (by positivity)

theorem cost_sum (m : ℝ) (hm : 0 ≤ m) :
    Summable (fun n => cost m (2^n) (W.A n) (W.B n)) :=
  cost_summable hm W.A_nonneg W.B_nonneg W.sq W.fourth

theorem fixed_sum (m : ℝ) (hm : 0 ≤ m) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun n => cost m (2^n) (W.A n + t/2^n) (W.B n)) := by
  have hh : Summable (fun n : ℕ => (t / 2^n)^2) := by
    simp_rw [div_eq_mul_inv,← inv_pow,mul_pow,← pow_mul,Nat.mul_comm _ 2,pow_mul]
    exact (summable_geometric_of_lt_one (r := ((2:ℝ)⁻¹)^2) (by norm_num) (by norm_num)).mul_left _
  exact cost_summable hm (fun n => add_nonneg (W.A_nonneg n) (by positivity)) W.B_nonneg
    (sum_sq_add W.sq hh) W.fourth

noncomputable def adjacent (n : ℕ) := W.A n + 2 * W.A (n+1)

theorem adj_sum (m : ℝ) (hm : 0 ≤ m) :
    Summable (fun n => cost m (2^n) (W.adjacent n) (W.B n)) := by
  refine cost_summable hm (fun n => add_nonneg (W.A_nonneg n)
    (mul_nonneg (by norm_num) (W.A_nonneg _))) W.B_nonneg (sum_sq_add W.sq ?_) W.fourth
  simp only [mul_pow]
  exact ((summable_nat_add_iff 1).mpr W.sq).mul_left _

end Window

end QINilpotent.PaperI.Mark
