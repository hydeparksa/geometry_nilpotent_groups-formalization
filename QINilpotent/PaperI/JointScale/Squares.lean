module

public import QINilpotent.PaperI.JointScale.Basic

/-! For p at least two the pointwise p-sum is dominated by the square function. Integration preserves its polynomial cost. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {A B : ℕ → ℝ≥0∞ → ℝ} {a : ℝ} {p : ℝ≥0∞}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : ℕ → Hilbert μ} {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}

theorem square_sum (u : ℕ → ℝ) (t : Finset ℕ) {v : ℝ} (h : ∑ n ∈ t, u n^2 ≤ v^2)
    (ha : 2 ≤ a) : ∑ n ∈ t, |u n|^a ≤ |v|^a := by
  have eq (z : ℝ) : |z|^a = (z^2)^(a/2) := by
    conv_lhs => rw [show a = (2:ℕ)*(a/2) by push_cast; ring]
    rw [Real.rpow_natCast_mul (abs_nonneg _),sq_abs]
  simp_rw [eq]
  exact (Real.sum_rpow_le_rpow_sum t (fun _ _ => sq_nonneg _) (by linarith)).trans
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) h (by linarith))

theorem moments_integral (hy : HasMoments μ Y) (hp : 0 < p.toReal) :
    lpNorm Y p μ ^ p.toReal = ∫ ω, |Y ω| ^ p.toReal ∂μ := by
  rw [← lpNorm_abs hy.meas p]
  exact lp_to_integral hy.abs (fun _ => abs_nonneg _) hp

theorem square_cost [IsFiniteMeasure μ] (h : Square μ X) :
    ScaleCost (fun n p => lpNorm (X n) p μ) := by
  obtain ⟨Y,hy,dom⟩ := h.majorant
  refine ⟨fun _ _ => lpNorm_nonneg,_,⟨fun _ => lpNorm_nonneg,hy.cost⟩,fun p hp ht t => ?_⟩
  have ha := two hp ht
  have pos : 0 < p.toReal := by linarith
  have int (n : ℕ) : Integrable (fun ω => |X n ω|^p.toReal) μ :=
    ((h.all n).rpow_abs pos).integrable
  simp_rw [moments_integral (h.all _) pos,moments_integral hy.all pos]
  rw [← integral_finsetSum _ (fun n _ => int n)]
  refine integral_mono_ae (integrable_finsetSum _ fun n _ => int n)
    (hy.all.rpow_abs pos).integrable ?_
  exact (dom t).mono fun ω hh => square_sum (fun n => X n ω) t hh ha

theorem cost_of_squares [IsFiniteMeasure μ] (h : Squares x) :
    ScaleCost (fun n p => size p (x n)) := square_cost h.raw

end QINilpotent.PaperI.OneThird
