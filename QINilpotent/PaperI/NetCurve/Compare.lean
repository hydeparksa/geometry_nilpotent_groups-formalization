module

public import QINilpotent.PaperI.NetCurve.Partition

/-! Uniform quantitative stability of horizontal lifting. An inverse polynomial mesh needs only this weaker modulus. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]

include H in
theorem curve_compare :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {f g : ℝ → G}, LipschitzWith 1 f → LipschitzWith 1 g →
      f 0 = 1 → g 0 = 1 →
      (∀ t ∈ Icc (0:ℝ) 1, dist (H.horizontal.p (f t)) (H.horizontal.p (g t)) ≤ ε) →
      ∀ n : ℕ, 2 ≤ n →
      dist (e.exp.symm (f 1)) (e.exp.symm (g 1)) ≤ B * ((n:ℝ) * ε + (n:ℝ)⁻¹) := by
  obtain ⟨A,hA,a⟩ := curve_step H
  obtain ⟨C,hC,c⟩ := insert_log H
  refine ⟨C*A,by positivity,?_⟩
  intro ε f g hf hg fo go h n hn
  have b := partition_error (q := fun s => e.exp.symm (f s * (g s)⁻¹))
    (a hf hg fo go h) hn
  have id : e.exp.symm 1 = 0 := by rw [← e.zero,e.exp.symm_apply_apply]
  rw [fo,go,inv_one,mul_one,id,dist_zero_right] at b
  have hf' := curve_unit hf fo (s := 1) ⟨zero_le_one,le_rfl⟩
  have hg' := curve_unit hg go (s := 1) ⟨zero_le_one,le_rfl⟩
  have u := c 1 (g 1) (f 1 * (g 1)⁻¹) (by simp) (by linarith)
    ((right_size _ _).trans (by linarith))
  rw [one_mul,inv_mul_cancel_right,one_mul] at u
  rw [mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_left b hC)

end QINilpotent.PaperI.Geometry
