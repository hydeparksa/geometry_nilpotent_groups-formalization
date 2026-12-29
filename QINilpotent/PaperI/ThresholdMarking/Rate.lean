module

public import QINilpotent.PaperI.ThresholdPair.Finite

/-! Control by the dyadic sum is preserved by finite sums and fixed continuous linear operations. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
variable {w : ℝ → ℝ} {D E : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]

def Rate (w : ℝ → ℝ) (x : ℕ → E) := ∃ k : ℝ, 0 ≤ k ∧ ∀ j, ‖x j‖ ≤ k * budget w j

namespace Rate
variable {x y : ℕ → E}

theorem const (hw : Envelope w) (a : E) : Rate w (fun _ => a) :=
  ⟨_,norm_nonneg _,fun j => le_mul_of_one_le_right (norm_nonneg _) (budget_one hw j)⟩

theorem add (hx : Rate w x) (hy : Rate w y) : Rate w (fun j => x j + y j) := by
  obtain ⟨a,ha,ax⟩ := hx
  obtain ⟨b,hb,by'⟩ := hy
  refine ⟨a+b,add_nonneg ha hb,fun j => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ax j) (by' j))

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℕ → E} (h : ∀ i, Rate w (f i)) :
    Rate w (fun j => ∑ i, f i j) := by
  choose k hk he using h
  refine ⟨∑ i, k i,Finset.sum_nonneg (fun i _ => hk i),fun j => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => he i j)

variable [NormedSpace ℝ E]

theorem map [NormedSpace ℝ D] (A : E →L[ℝ] D) (hx : Rate w x) : Rate w (fun j => A (x j)) := by
  obtain ⟨a,ha,ax⟩ := hx
  refine ⟨‖A‖*a,by positivity,fun j => ?_⟩
  rw [mul_assoc]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ax j) (norm_nonneg _))

theorem scale (a : ℝ) (hx : Rate w x) : Rate w (fun j => a • x j) :=
  hx.map (a • (1 : E →L[ℝ] E))

theorem vector (a : E) {f : ℕ → ℝ} (hf : Rate w f) : Rate w (fun j => f j • a) :=
  hf.map ((1 : ℝ →L[ℝ] ℝ).smulRight a)

end Rate

end Threshold

end QINilpotent.PaperI
