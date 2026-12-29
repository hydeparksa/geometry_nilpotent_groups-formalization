module

public import QINilpotent.PaperI.ListScale.Orthogonal

/-! Comparison of a sharp tail with a smooth average of the full sum. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}

theorem Averages.modulus (h : Averages A M C d) (i : ℤ) (x : Hilbert μ) :
    |A i x| ≤ A i |x| := by
  refine sup_le (h.mono _ (le_abs_self x)) ?_
  rw [← map_neg]
  exact h.mono _ (neg_le_abs x)

theorem peak_square (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    ‖peak s (fun i => |u i|)‖ ^ 2 ≤ ∑ i ∈ s, ‖u i‖ ^ 2 := by
  rw [norm_sq_eq,← Shape.square_integral]
  have mm : MemLp (Shape.square.field s u) 2 μ := by
    refine (memLp_finsetSum s (fun i _ => (Lp.memLp (u i)).norm)).mono
      (Shape.square.measurable s u).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ Shape.square.field s u ω from Shape.square.nonneg _ _),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Shape.square.le_total _ _
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) mm.integrable_sq
  filter_upwards [peak_ae s (fun i => |u i|),ae_all_iff.mpr (fun i => Lp.coeFn_abs (u i))]
    with ω e k
  rw [e]
  apply pow_le_pow_left₀ (peak_nonneg _ _)
  exact peak_le (Shape.square.nonneg _ _) fun i hi => (k i).le.trans (Shape.field_le hi u ω)

def Approx (T A : ℤ → Hilbert μ →L[ℝ] Hilbert μ) (R ρ : ℝ) : Prop :=
  ∀ i j x, ‖(if i ≤ j then T j x else 0) - A i (T j x)‖ ≤ R * decay ρ i j * ‖x‖

theorem Approx.error (h : Approx T A R ρ) (hr : 0 ≤ ρ) (hd : ρ < 1)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    ‖peak s (fun i => |(∑ j ∈ Shape.tail s i, T j (u j)) -
      A i (∑ j ∈ s, T j (u j))|)‖ ^ 2 ≤ (R * total ρ) ^ 2 * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  apply (peak_square s (fun i => (∑ j ∈ Shape.tail s i, T j (u j)) -
    A i (∑ j ∈ s, T j (u j)))).trans
  rw [mul_pow,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (schur hr hd s fun j => ‖u j‖) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Shape.tail,Finset.sum_filter,map_sum,← Finset.sum_sub_distrib,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j _ => (h i j (u j)).trans (mul_assoc _ _ _).le

end QINilpotent.PaperI.Transfer
