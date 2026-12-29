module

public import QINilpotent.PaperI.NetCurve.Difference

/-! Uniform local estimate for the logarithm of the right quotient of two unit-speed curves. -/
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
variable {ε : ℝ} {f g : ℝ → G}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (f₀ : f 0 = 1) (g₀ : g 0 = 1)
    (close : ∀ t ∈ Icc (0:ℝ) 1, dist (H.horizontal.p (f t)) (H.horizontal.p (g t)) ≤ ε)

omit [IsIsometricSMul G G] [IsTopologicalGroup G] in
theorem curve_unit (hf : LipschitzWith 1 f) (f₀ : f 0 = 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    dist (f s) 1 ≤ 1 := by
  have h := hf.dist_le_mul s 0
  rw [f₀,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg hs.1] at h
  exact h.trans hs.2

include H in
theorem curve_step :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {f g : ℝ → G}, LipschitzWith 1 f → LipschitzWith 1 g →
      f 0 = 1 → g 0 = 1 →
      (∀ t ∈ Icc (0:ℝ) 1, dist (H.horizontal.p (f t)) (H.horizontal.p (g t)) ≤ ε) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist s t ≤ 1/2 →
      dist (e.exp.symm (f t * (g t)⁻¹)) (e.exp.symm (f s * (g s)⁻¹)) ≤
        B * (ε + dist s t ^ 2) := by
  obtain ⟨A,hA,a⟩ := quadratic_log H
  obtain ⟨C,hC,c⟩ := insert_log H
  refine ⟨C * (A * 4),by positivity,?_⟩
  intro ε f g hf hg fo go h s hs t ht sm
  let z := ((f s)⁻¹*f t) * ((g s)⁻¹*g t)⁻¹
  have hz : dist z 1 ≤ 2 * dist s t := by
    refine (right_size _ _).trans ?_
    rw [increment_size,increment_size,two_mul]
    simpa only [NNReal.coe_one,one_mul] using add_le_add (hf.dist_le_mul s t) (hg.dist_le_mul s t)
  have hy : dist (g s)⁻¹ 1 ≤ 1 := by
    rw [← dist_mul_left (g s),mul_inv_cancel,mul_one,dist_comm]
    exact curve_unit hg go hs
  have hi := c (f s) (g s)⁻¹ z (by linarith [curve_unit hf fo hs]) (by linarith) (by linarith)
  rw [show f s * z * (g s)⁻¹ = f t * (g t)⁻¹ by dsimp only [z]; group] at hi
  rw [mul_assoc C,mul_assoc A]
  refine hi.trans (mul_le_mul_of_nonneg_left ((a z (by linarith)).trans
    (mul_le_mul_of_nonneg_left ?_ hA)) hC)
  have he := (increment_projection H (f s) (f t) (g s) (g t)).trans (add_le_add (h s hs) (h t ht))
  have hp := pow_le_pow_left₀ dist_nonneg hz 2
  change ‖H.horizontal.p z‖ ≤ ε + ε at he
  nlinarith [norm_nonneg (H.horizontal.p z)]

end QINilpotent.PaperI.Geometry
