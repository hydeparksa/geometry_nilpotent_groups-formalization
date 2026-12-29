module

public import QINilpotent.PaperI.CoarseMetric.Isomorphism

/-! The converse implication for left invariant length distances. Compactness of one ball suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped Pointwise ContDiff

variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [Group H] [MetricSpace H] [IsIsometricSMul H H]
    [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem coarse_bound (u : Subdivision G) (f : G ≃ₜ* H) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ x y, dist (f x) (f y) ≤ k * (dist x y + 1) := by
  obtain ⟨r,hr⟩ := ((u.compact 1).image f.continuous).isBounded.subset_closedBall (1 : H)
  let k := max 1 r
  have pos : 1 ≤ k := le_max_left _ _
  have sub (x y : G) : dist 1 (f (x*y)) ≤ dist 1 (f x) + dist 1 (f y) := by
    rw [map_mul]
    exact (dist_triangle _ (f x) _).trans (by rw [← dist_mul_left (f x) 1 (f y),mul_one])
  have bound (g : G) (hg : g ∈ unitBall G) : dist 1 (f g) ≤ k := by
    rw [dist_comm]
    exact (mem_closedBall.mp (hr (mem_image_of_mem f hg))).trans (le_max_right _ _)
  refine ⟨k,pos,fun x y => ?_⟩
  let n := ⌊dist x y⌋₊ + 1
  have hn : dist x y < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (dist x y)
  have he := ball_bound (a := fun g => dist 1 (f g)) (by simp) sub bound n _ (u.unit hn)
  rw [map_mul,map_inv,← dist_mul_left (f x) 1,mul_inv_cancel_left,mul_one] at he
  apply he.trans
  rw [show (n : ℝ) = (⌊dist x y⌋₊ : ℝ) + 1 by simp [n]]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le dist_nonneg) _)
    (zero_le_one.trans pos)

variable [IsTopologicalGroup H] [LocallyCompactSpace H]

theorem quasi_of_iso (u : Subdivision G) (v : Subdivision H) (f : G ≃ₜ* H) :
    ∃ L c, QuasiIsometry L c f := by
  obtain ⟨r,hr,h⟩ := coarse_bound u f
  obtain ⟨s,_,g⟩ := coarse_bound v f.symm
  let k := max r s
  have hk : 1 ≤ k := hr.trans (le_max_left _ _)
  refine ⟨k,k,hk,zero_le_one.trans hk,fun x y => ?_,fun x y => ?_,fun z => ?_⟩
  · simpa only [mul_add,mul_one] using (h x y).trans
      (mul_le_mul_of_nonneg_right (show r ≤ k from le_max_left _ _) (by positivity))
  · have le := (g (f x) (f y)).trans
      (mul_le_mul_of_nonneg_right (show s ≤ k from le_max_right _ _) (by positivity))
    rw [f.symm_apply_apply,f.symm_apply_apply,← inv_mul_le_iff₀ (one_pos.trans_le hk)] at le
    linarith
  · exact ⟨f.symm z,by rw [f.apply_symm_apply,dist_self]; exact zero_le_one.trans hk⟩

end QINilpotent.PaperI.Scaling
