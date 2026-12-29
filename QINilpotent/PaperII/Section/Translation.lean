module

public import QINilpotent.PaperII.Section.LocalDegree

/-! Slide a target test function from the value of the section to a
nearby point missed by its compact image. The degree then vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Section
open Module Filter Topology Set Metric MeasureTheory Measure Degree
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s F g h : L → L} {χ ψ η : L → ℝ} {x y : L} {r : ℝ}
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

theorem translate {a : L} {δ : ℝ} (q : r ≤ δ)
    (miss : ∀ z ∈ tsupport χ, 2 * r ≤ dist (s z) y)
    (gap : ∀ z ∈ tsupport (fderiv ℝ χ), 3 * δ ≤ dist (s z) a)
    (near : dist y a < δ)
    (b : ContDiff ℝ ∞ χ) (c : HasCompactSupport χ)
    (d : ContDiff ℝ ∞ η) (e : ∀ w, η w ≠ 0 → dist w a < r)
    (u : ContDiff ℝ ∞ g) (v : ∀ z, dist (g z) (s z) < r) :
    chartIntegral ν χ η g = 0 := by
  let G : ℝ × L → L := fun w => g w.2 - w.1 • (y - a)
  have sm : ContDiff ℝ ∞ G :=
    (u.comp contDiff_snd).sub (contDiff_fst.smul contDiff_const)
  have kill (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : L) (hz : fderiv ℝ χ z ≠ 0) :
      η (G (t,z)) = 0 := by
    by_contra n
    have d1 : dist (g z) (G (t,z)) ≤ dist y a := by
      simp only [G,dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have d2 := dist_triangle (g z) (G (t,z)) a
    have d3 := dist_triangle (s z) (g z) a
    rw [dist_comm (s z) (g z)] at d3
    linarith [gap z (subset_tsupport _ hz),v z,e _ n]
  have first : (fun z => G (0,z)) = g := by simp [G]
  rw [← first,smooth_homotopy ν b c d sm kill]
  unfold chartIntegral
  convert integral_zero L ℝ (μ := ν) using 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases k : χ z = 0
  · simp [k]
  have last : η (G (1,z)) = 0 := by
    by_contra n
    have t : dist (G (1,z)) a = dist (g z) y := by
      rw [dist_eq_norm,dist_eq_norm]
      simp only [G,one_smul]
      congr 1
      abel
    have m := e _ n
    rw [t] at m
    linarith [miss z (subset_tsupport _ k),dist_triangle_left (s z) y (g z),dist_comm (s z) (g z),dist_comm (g z) y,v z]
  simp [last]

end QINilpotent.PaperII.Section
