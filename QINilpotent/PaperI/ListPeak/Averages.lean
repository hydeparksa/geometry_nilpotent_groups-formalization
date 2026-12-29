module

public import QINilpotent.PaperI.ListPeak.Linear

/-! An abstract family of positive self-adjoint averages on dyadic scales.
An average at a shorter scale only enlarges the longer-scale support by a
bounded number of dyadic steps. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {f g : ι → Hilbert μ} {s : Finset ι}

structure Averages (A : ℤ → Hilbert μ →L[ℝ] Hilbert μ) (M C : ℝ) (d : ℤ) : Prop where
  positive : 0 ≤ M
  enlarge : 0 ≤ C
  bound : ∀ n x, ‖A n x‖ ≤ M * ‖x‖
  pos : ∀ n {x}, 0 ≤ x → 0 ≤ A n x
  adj : ∀ n x y, ⟪A n x,y⟫ = ⟪x,A n y⟫
  twice : ∀ {i j : ℤ}, i ≤ j → ∀ {x}, 0 ≤ x → A i (A j x) ≤ C • A (j+d) x

variable {A : ℤ → Hilbert μ →L[ℝ] Hilbert μ} {M C : ℝ} {d : ℤ}
    {u : ℤ → Hilbert μ} {t : Finset ℤ}

namespace Averages

variable (h : Averages A M C d)
include h

theorem pair (k i j : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⟪A (i+k) x,A (j+k) y⟫ ≤ C *
      (⟪x,A (j+(k+d)) y⟫ + ⟪y,A (i+(k+d)) x⟫) := by
  rw [← add_assoc,← add_assoc,mul_add]
  rcases le_total i j with ij|ji
  · rw [h.adj,← real_inner_smul_right]
    exact (inner_mono hx (h.twice (add_le_add_left ij k) hy)).trans
      (le_add_of_nonneg_right (mul_nonneg h.enlarge (inner_nonnegative hy (h.pos _ hx))))
  · rw [real_inner_comm,h.adj,← real_inner_smul_right y]
    exact (inner_mono hy (h.twice (add_le_add_left ji k) hx)).trans
      (le_add_of_nonneg_left (mul_nonneg h.enlarge (inner_nonnegative hx (h.pos _ hy))))

theorem step (hu : ∀ i ∈ t, 0 ≤ u i) (k : ℤ) :
    ‖∑ i ∈ t, A (i+k) (u i)‖ ^ 2 ≤
      2 * C * ‖∑ i ∈ t, u i‖ * ‖∑ j ∈ t, A (j+(k+d)) (u j)‖ := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  calc
    _ ≤ ∑ i ∈ t, ∑ j ∈ t, C * (⟪u i,A (j+(k+d)) (u j)⟫ + ⟪u j,A (i+(k+d)) (u i)⟫) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [inner_sum]
      exact Finset.sum_le_sum fun j hj => h.pair k i j (hu _ hi) (hu _ hj)
    _ = 2 * C * ⟪∑ i ∈ t, u i,∑ j ∈ t, A (j+(k+d)) (u j)⟫ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => ⟪u j,A (i+(k+d)) (u i)⟫)]
      rw [sum_inner]
      simp only [inner_sum]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2*C)]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (mul_nonneg (by norm_num) h.enlarge)

end Averages

end QINilpotent.PaperI.Transfer
