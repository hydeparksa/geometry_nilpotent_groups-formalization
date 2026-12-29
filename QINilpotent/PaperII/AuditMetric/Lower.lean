module

public import QINilpotent.PaperII.AuditMetric.Tests

/-! A single bump, translated and rescaled, separates any prescribed pair of points. This avoids any prior metric regularity assumption on the horizontal curves. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c)

include H

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem scaled_test {u : G → ℝ} (hu : smooth e u) {r : ℝ} (p : 0 < r) (x : G) :
    let m (g : G) := D.δ r (x⁻¹ * g)
    smooth e (u ∘ m) ∧ ∀ g v, field e (i v) (u ∘ m) g = field e (i (r • v)) u (m g) := by
  intro m
  have sm : smooth e (u ∘ m) := by
    have hu' : smooth e (u ∘ (D.δ r)) := by
      simpa only [smooth,Function.comp_def,D.linear_exp e p] using
        ContDiff.comp hu (D.linear e r).contDiff
    exact smoothLaw.translate H.smooth hu' x⁻¹
  refine ⟨sm,fun g v => ?_⟩
  apply (field_zero H.smooth sm g (i v)).unique
  have eq (s : ℝ) : (u ∘ m) (g * e.exp (s • i v)) = u (m g * e.exp (s • i (r • v))) := by
    simp only [Function.comp_apply,m,← mul_assoc,map_mul]
    rw [← map_smul,H.scale p,smul_comm r,map_smul i s]
  simp only [eq]
  exact field_zero H.smooth hu (m g) _

variable [IsIsometricSMul G G]

theorem lower : ∃ C : ℝ, 0 < C ∧ ∀ x y, ∀ t ∈ costs e i x y, dist x y ≤ C * t := by
  obtain ⟨u,s,_,a⟩ := test_bump (e := e) (ball_mem_nhds (1:G) zero_lt_one) (subset_univ _)
  obtain ⟨C,p,b⟩ := test_bound H.smooth u i
  refine ⟨C,p,fun x y t h => ?_⟩
  rcases eq_or_ne x y with rfl|ne
  · rw [dist_self]
    exact mul_nonneg p.le (costs_nonneg h)
  let r := (dist x y)⁻¹
  have hr : 0 < r := inv_pos.mpr (dist_pos.mpr ne)
  let m (g : G) := D.δ r (x⁻¹ * g)
  obtain ⟨sm,grad⟩ := scaled_test H (test_smooth u) hr x
  have bd (g : G) (v : V) : ‖field e (i v) (u.val ∘ m) g‖ ≤ C * r * ‖v‖ := by
    rw [grad,mul_assoc]
    simpa only [norm_smul,Real.norm_of_nonneg hr.le] using b (m g) (r • v)
  have f : (u.val ∘ m) x = 1 := by simp [m,a]
  have d : dist (m y) 1 = 1 := by
    rw [show (1:G) = D.δ r 1 from (map_one _).symm,D.scale hr,
      ← dist_mul_left x, mul_inv_cancel_left,mul_one,dist_comm y x]
    exact inv_mul_cancel₀ (dist_pos.mpr ne).ne'
  have z : (u.val ∘ m) y = 0 := by
    by_contra hn
    exact (lt_irrefl 1) (d ▸ mem_ball.mp (s (subset_tsupport _ hn)))
  have l := curve_bound H.smooth sm bd h
  rw [z,f,zero_sub,norm_neg,norm_one,mul_comm C,mul_assoc] at l
  simpa only [mul_one] using (le_inv_mul_iff₀ (dist_pos.mpr ne)).mp l

end QINilpotent.PaperII.Audit
