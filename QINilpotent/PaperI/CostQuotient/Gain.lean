module

public import QINilpotent.PaperI.CostQuotient.Doubling

/-! Remove the other letter’s length and sum the doubling errors towards infinity. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}

theorem gain_of_doubling {b : ℝ} (ha : 0 < a) (hx : ∀ t, All (x t))
    (lim : Little (moments x))
    (hd : Below (a+b) (moments (fun r : ℝ =>
      r^b • (x (2*r^a) - (2 : ℝ) • x (r^a))))) : Below 1 (moments x) := by
  apply lim.gain (q := 2) (by norm_num)
  apply Below.weighted_ray (b := b) ha
  refine hd.mono ?_
  intro r hr p hp ht
  have hh := size_diff (hx (2*r^a)) ((hx (r^a)).smul 2) (le_trans (by norm_num) hp) ht
  rw [size_smul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm] at hh
  unfold moments
  rw [size_smul,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ r) _)]
  exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by linarith) _)

end QINilpotent.PaperI.Scaling
