module

public import QINilpotent.PaperI.ListTail.Local

/-! Geometric decay of interactions between two scales and its summation. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}

noncomputable def decay (ρ : ℝ) (i j : ℤ) := ρ ^ (i-j).natAbs

noncomputable def total (ρ : ℝ) := 2 * (1-ρ)⁻¹

variable {ρ : ℝ}

theorem decay_symm (ρ : ℝ) (i j : ℤ) : decay ρ i j = decay ρ j i := by
  rw [decay,decay,show (i-j).natAbs = (j-i).natAbs by omega]

theorem decay_nonneg (hr : 0 ≤ ρ) (i j : ℤ) : 0 ≤ decay ρ i j := pow_nonneg hr _

theorem total_ge (hr : 0 ≤ ρ) (h : ρ < 1) : 1 ≤ total ρ := by
  rw [total,← div_eq_mul_inv]
  exact (le_div_iff₀ (by linarith : 0 < 1-ρ)).mpr (by linarith)

theorem total_nonneg (h : ρ < 1) : 0 ≤ total ρ :=
  mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr h.le))

theorem decay_sum (hr : 0 ≤ ρ) (h : ρ < 1) (s : Finset ℤ) (i : ℤ) :
    ∑ j ∈ s, decay ρ i j ≤ total ρ := by
  have bound (t : Finset ℤ) (inj : Set.InjOn (fun j => (i-j).natAbs) t) :
      ∑ j ∈ t, decay ρ i j ≤ (1-ρ)⁻¹ := by
    have hg := hasSum_geometric_of_lt_one hr h
    rw [← hg.tsum_eq]
    simpa only [Finset.sum_image inj,decay] using hg.summable.sum_le_tsum
      (t.image (fun j => (i-j).natAbs)) (fun d _ => pow_nonneg hr d)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j ≤ i),total,two_mul]
  apply add_le_add
  · apply bound
    intro j hj k hk e
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    dsimp at e
    omega
  · apply bound
    intro j hj k hk e
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    dsimp at e
    omega

theorem schur_column (hr : 0 ≤ ρ) (h : ρ < 1) (s : Finset ℤ) (a : ℤ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, decay ρ i j * a j ^ 2) ≤ total ρ * ∑ j ∈ s, a j ^ 2 := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [fun i => decay_symm ρ j i] using decay_sum hr h s j) (sq_nonneg _)

theorem schur (hr : 0 ≤ ρ) (h : ρ < 1) (s : Finset ℤ) (a : ℤ → ℝ) :
    (∑ i ∈ s, (∑ j ∈ s, decay ρ i j * a j) ^ 2) ≤
      total ρ ^ 2 * ∑ j ∈ s, a j ^ 2 := by
  rw [pow_two,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (schur_column hr h s a) (total_nonneg h))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e (j : ℤ) : 0 ≤ decay ρ i j * a j ^ 2 :=
    mul_nonneg (decay_nonneg hr _ _) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (decay_sum hr h s i)
    (Finset.sum_nonneg fun j _ => e j))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => decay_nonneg hr _ _)
    (fun j _ => e j) (fun j _ => ?_)
  rw [mul_pow,pow_two,mul_assoc]

end QINilpotent.PaperI.Transfer
