module

public import QINilpotent.PaperII.AuditMetric.Step

/-! Uniformly bounded horizontal words on the unit ball give a linear bound for the length of a joining horizontal curve. -/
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

omit [FiniteDimensional ℝ V] in
theorem reach_words {n : ℕ} {a : ℝ} {y : G} (h : y ∈ Energy.words H.horizontal a n)
    (x : G) : reach e i x (x*y) n (n*a) := by
  induction n generalizing y with
  | zero =>
    rw [show y = (1:G) from h,mul_one,Nat.cast_zero,zero_mul]
    exact reach_zero _ _ _
  | succ n ih =>
    obtain ⟨y,h,v,b,rfl⟩ := h
    obtain ⟨f,u,K,k,a',l⟩ := (ih h).step H.smooth v
    rw [← mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact ⟨f,u,K,k,a',l.trans (add_le_add_right b _)⟩

variable [IsIsometricSMul G G]

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ x y, ∃ t ∈ costs e i x y, t ≤ C * dist x y := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨n,a,_,p,_,u,_⟩ := Energy.words_ball H.generates 1
  refine ⟨n*a+1,by positivity,fun x y => ?_⟩
  rcases eq_or_ne x y with rfl|ne
  · obtain ⟨f,v,_,_,b,l⟩ := reach_zero e i x
    rw [dist_self,mul_zero]
    exact ⟨_,⟨_,f,v,b,rfl⟩,l⟩
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr ne
  have b : (D.δ r).symm (x⁻¹*y) ∈ closedBall (1:G) 1 := by
    rw [mem_closedBall,← mul_le_mul_iff_right₀ hr,← D.scale hr,MulEquiv.apply_symm_apply,
      map_one,← dist_mul_left x,mul_inv_cancel_left,mul_one,dist_comm y x,mul_one]
  have w := Energy.words_scale hr (u b)
  rw [MulEquiv.apply_symm_apply] at w
  have t := reach_words H w x
  rw [mul_inv_cancel_left] at t
  obtain ⟨f,v,_,_,h,l⟩ := t
  refine ⟨_,⟨_,f,v,h,rfl⟩,l.trans ?_⟩
  change _ ≤ (n*a+1)*r
  rw [mul_comm r,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le hr.le

end QINilpotent.PaperII.Audit
