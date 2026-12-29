module

public import QINilpotent.PaperI.ListPeak.Averages

/-! The maximal L² bound. Taking the supremum over common shifts of the
finite scale set absorbs the enlargement without an endpoint error. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {f g : ι → Hilbert μ} {s : Finset ι}
variable {A : ℤ → Hilbert μ →L[ℝ] Hilbert μ} {M C : ℝ} {d : ℤ}
    {u : ℤ → Hilbert μ} {t : Finset ℤ}

theorem shifted_bound {b : ℤ → ℝ} {a : ℝ} (hb : BddAbove (range b))
    (pos : ∀ i, 0 ≤ b i) (ha : 0 ≤ a) (step : ∀ i, b i ^ 2 ≤ a * b (i+d)) :
    b 0 ≤ a := by
  let m := ⨆ i, b i
  have hm : 0 ≤ m := (pos 0).trans (le_ciSup hb _)
  have le : m ≤ Real.sqrt (a*m) := by
    refine ciSup_le fun i => Real.le_sqrt_of_sq_le ?_
    exact (step i).trans (mul_le_mul_of_nonneg_left (le_ciSup hb _) ha)
  have e := (Real.le_sqrt hm (mul_nonneg ha hm)).mp le
  apply (le_ciSup hb _).trans
  change m ≤ a
  nlinarith [sq_nonneg (m-a)]

namespace Averages

variable (h : Averages A M C d)
include h

theorem dual (hu : ∀ i ∈ t, 0 ≤ u i) :
    ‖∑ i ∈ t, A i (u i)‖ ≤ 2 * C * ‖∑ i ∈ t, u i‖ := by
  let b (k : ℤ) := ‖∑ i ∈ t, A (i+k) (u i)‖
  have hb : BddAbove (range b) := by
    refine ⟨∑ i ∈ t, M * ‖u i‖,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h.bound _ _)
  have nn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.enlarge)
    (norm_nonneg (∑ i ∈ t, u i))
  simpa only [b,add_zero] using shifted_bound hb (fun _ => norm_nonneg _) nn (h.step hu)

theorem maximal (t : Finset ℤ) (x : Hilbert μ) :
    ‖peak t (fun i => A i x)‖ ≤ 2 * C * ‖x‖ := by
  let y := peak t (fun i => A i x)
  obtain ⟨g,n,k,e⟩ := linearise t (fun i => A i x) (peak_nonneg t (fun i => A i x))
  have kn : ‖∑ i ∈ t, g i‖ ≤ ‖y‖ := norm_mono (Finset.sum_nonneg n) k
  have bound : ‖y‖ ^ 2 ≤ 2 * C * ‖y‖ * ‖x‖ := by
    calc
      _ = ⟪∑ i ∈ t, A i (g i),x⟫ := by
        rw [← real_inner_self_eq_norm_sq,sum_inner]
        simp_rw [h.adj]
        exact e
      _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h.dual n).trans (mul_le_mul_of_nonneg_left kn
          (mul_nonneg (by norm_num) h.enlarge))) (norm_nonneg _))
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with zero|pos
  · rw [← zero]
    exact mul_nonneg (mul_nonneg (by norm_num) h.enlarge) (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ pos
    rw [← pow_two,mul_right_comm (2*C)]
    exact bound

end Averages

end QINilpotent.PaperI.Transfer
