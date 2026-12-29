module

public import QINilpotent.PaperI.ExampleMetric.Bi
public import QINilpotent.PaperI.CoarseMetric.Segments

/-! Subdividing exponential polygons proves the length space property, including for non-Euclidean norms. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set
open Geometry PaperII.Weak Metric Filter Topology Scaling
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}

theorem split_length (w : Polygon e LinearMap.id x s) (hr : 0 < r) (hrs : r ≤ s) :
    ∃ z, length e z ≤ r ∧ length e (z⁻¹*x) ≤ s-r := by
  induction w with
  | start => exact (not_le_of_gt hr hrs).elim
  | @step g a wa v ih =>
    rw [LinearMap.id_apply]
    by_cases h : r ≤ a
    · obtain ⟨z,hz,hg⟩ := ih h
      refine ⟨z,hz,?_⟩
      rw [← mul_assoc,add_sub_right_comm]
      exact (length_mul e _ _).trans (add_le_add hg (by simpa using length_log e (e.exp v)))
    have hv : 0 < ‖v‖ := by linarith
    let u := (r-a)/‖v‖
    have hu : 0 < u := div_pos (sub_pos.mpr (not_le.mp h)) hv
    have h₁ : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_iff₀ hv).mpr (by linarith))
    have h₂ : u * ‖v‖ = r-a := div_mul_cancel₀ _ hv.ne'
    have h₃ (t : ℝ) (ht : 0 ≤ t) : length e (e.exp (t • v)) ≤ t * ‖v‖ := by
      simpa only [e.exp.symm_apply_apply,norm_smul,Real.norm_of_nonneg ht]
        using length_log e (e.exp (t • v))
    refine ⟨g * e.exp (u • v),(length_mul e _ _).trans ?_,?_⟩
    · linarith [length_le e wa,h₃ u hu.le]
    · have eq := e.line v u (1-u)
      rw [add_sub_cancel,one_smul] at eq
      rw [eq,mul_inv_rev, mul_assoc,inv_mul_cancel_left,inv_mul_cancel_left]
      exact (h₃ (1-u) h₁).trans (by linarith)

theorem subdivision [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (law : smoothLaw e) : let _ := metric e law; Subdivision G := by
  intro m x y r s hr hs hxy
  change length e (x⁻¹*y) < r+s at hxy
  have hh := (le_length e (x := x⁻¹*y)).not.mp (not_le_of_gt hxy)
  push Not at hh
  obtain ⟨t,wt,ht⟩ := hh
  by_cases h : r ≤ t
  · obtain ⟨z,hz,hg⟩ := split_length e wt hr h
    refine ⟨x*z,?_,?_⟩
    · change length e (x⁻¹ * (x*z)) ≤ r
      rwa [inv_mul_cancel_left]
    · change length e ((x*z)⁻¹ * y) < s
      rw [mul_inv_rev,mul_assoc]
      exact hg.trans_lt (by linarith)
  · exact ⟨y,(length_le e wt).trans (not_le.mp h).le,by simpa only [dist_self]⟩

end QINilpotent.PaperI.Examples.Paths
