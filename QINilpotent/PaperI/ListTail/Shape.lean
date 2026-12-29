module

public import QINilpotent.PaperI.ListPeak.Estimate

/-! The two shapes of a finite partial sum. Orthogonal coordinates give a
square function, while a common scalar coordinate gives the adjoint sum. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

inductive Shape where
  | square
  | scalar

namespace Shape

variable (q : Shape) (s : Finset ℤ) (f g : ℤ → ℝ)

noncomputable def read : Shape → Finset ℤ → (ℤ → ℝ) → ℝ
  | square, s, f => Real.sqrt (∑ i ∈ s, f i ^ 2)
  | scalar, s, f => |∑ i ∈ s, f i|

theorem nonneg : 0 ≤ q.read s f := by
  cases q with
  | square => exact Real.sqrt_nonneg _
  | scalar => exact abs_nonneg _

theorem read_sq : square.read s f ^ 2 = ∑ i ∈ s, f i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem read_congr (e : ∀ i ∈ s, f i = g i) : q.read s f = q.read s g := by
  cases q with
  | square => exact congrArg Real.sqrt (Finset.sum_congr rfl fun i hi => by rw [e i hi])
  | scalar => exact congrArg abs (Finset.sum_congr rfl e)

theorem le_total : q.read s f ≤ ∑ i ∈ s, |f i| := by
  cases q with
  | scalar => exact Finset.abs_sum_le_sum_abs _ _
  | square =>
    rw [← sq_le_sq₀ (square.nonneg s f) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      read_sq,pow_two,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (f j)) hi)
      (abs_nonneg _)

theorem triangle :
    q.read s (fun i => f i - g i) ≤ q.read s f + q.read s g := by
  cases q with
  | scalar =>
    rw [read,read,read,Finset.sum_sub_distrib]
    exact abs_sub _ _
  | square =>
    have cs : -(square.read s f * square.read s g) ≤ ∑ i ∈ s, f i * g i := by
      apply neg_le_of_abs_le
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (square.nonneg _ _)
        (square.nonneg _ _))).mp
      rw [sq_abs,mul_pow,read_sq,read_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [← sq_le_sq₀ (square.nonneg s _) (add_nonneg (square.nonneg _ _) (square.nonneg _ _)),
      read_sq,add_sq,read_sq,read_sq]
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    linarith

theorem compare :
    q.read s f ≤ q.read s g + q.read s (fun i => f i - g i) := by
  have e := q.triangle s g (fun i => g i - f i)
  simp only [sub_sub_cancel] at e
  have k : q.read s (fun i => g i - f i) = q.read s (fun i => f i - g i) := by
    cases q with
    | scalar => simp only [read,Finset.sum_sub_distrib,abs_sub_comm]
    | square =>
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => by ring)
  rwa [k] at e

theorem diff_le :
    q.read s f ≤ q.read s g + ∑ i ∈ s, |f i - g i| :=
  (q.compare s f g).trans (add_le_add le_rfl (q.le_total _ _))

end Shape

end QINilpotent.PaperI.Transfer
