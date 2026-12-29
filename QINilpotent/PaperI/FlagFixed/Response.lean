module

public import QINilpotent.PaperI.FlagFixed.Cost

/-! Trilinearity makes the response a filtration for every trial, even when the trial itself is unordered. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] 
namespace Trial
variable (u : Trial V) (t : Triple V Z) (θ : ℝ)

theorem cost_zero : u.cost t θ 0 = 0 := by
  apply le_antisymm _ (u.cost_nonneg _ _ _)
  apply u.cost_le t θ le_rfl
  simp

theorem cost_add (x y : V) :
    u.cost t θ (x+y) ≤ max (u.cost t θ x) (u.cost t θ y) := by
  apply u.cost_le t θ ((u.cost_nonneg t θ x).trans (le_max_left _ _))
  intro v w n
  by_cases a : t.T x v w = 0
  · have h : t.T y v w ≠ 0 := by simpa [a] using n
    exact (u.le_cost t θ h).trans (le_max_right _ _)
  · exact (u.le_cost t θ a).trans (le_max_left _ _)

theorem cost_scale (c : ℝ) (x : V) : u.cost t θ (c • x) ≤ u.cost t θ x := by
  apply u.cost_le t θ (u.cost_nonneg t θ x)
  intro v w n
  apply u.le_cost
  intro h
  exact n (by simp [h])

noncomputable def response : Height V where
  val x := max 0 (1 - u.cost t θ x)
  finite := ((u.cost_finite t θ).image (fun r => max 0 (1 - r))).subset (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,mem_range_self x,rfl⟩)
  top x := max_le zero_le_one (sub_le_self _ (u.cost_nonneg t θ x))
  zero := by simp [cost_zero]
  add x y := by
    have d := u.cost_add t θ x y
    rcases le_total (u.cost t θ x) (u.cost t θ y) with l | l
    · rw [max_eq_right l] at d
      exact (min_le_right _ _).trans (max_le_max le_rfl (sub_le_sub_left d _))
    · rw [max_eq_left l] at d
      exact (min_le_left _ _).trans (max_le_max le_rfl (sub_le_sub_left d _))
  scale c x := max_le_max le_rfl (sub_le_sub_left (u.cost_scale t θ c x) _)

theorem nonneg (x : V) : 0 ≤ (u.response t θ).val x := le_max_left _ _

theorem exact_at {x : V} (h : 0 < (u.response t θ).val x) :
    (u.response t θ).val x = 1 - u.cost t θ x := by
  change 0 < max 0 _ at h
  exact max_eq_right (lt_of_not_ge (fun n => h.ne (max_eq_left n).symm)).le

end Trial

end QINilpotent.PaperI.Flag
