module

public import QINilpotent.PaperI.TransportPositive.Compact

/-! Separating the origin from the convex hull of the image of the unit sphere gives a definite form or a nontrivial trace relation. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

theorem separate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    (∃ d : Dual ℝ F, ∀ x ≠ 0, 0 < d (B x x)) ∨
      ∃ (ι : Type) (_ : Fintype ι) (v : ι → E), (∃ i, v i ≠ 0) ∧ ∑ i, B (v i) (v i) = 0 := by
  let f := fun x => B x x
  have : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℝ F := isModuleTopologyOfFiniteDimensional
  have hc : Continuous f :=
    (IsModuleTopology.continuous_bilinear_of_finite_left B).comp
      (continuous_id.prodMk continuous_id)
  let s := f '' Metric.sphere (0 : E) 1
  have hs : IsCompact s := (isCompact_sphere _ _).image hc
  by_cases h : 0 ∈ convexHull ℝ s
  · right
    obtain ⟨ι,inst,z,w,hz,_,hw,one,eq⟩ := eq_pos_convex_span_of_mem_convexHull h
    choose x m e using fun i => show ∃ x ∈ Metric.sphere (0 : E) 1, f x = z i from
      hz (Set.mem_range_self i)
    refine ⟨ι,inst,fun i => Real.sqrt (w i) • x i,?_,?_⟩
    · have hι : Nonempty ι := by
        by_contra! hι
        simp at one
      obtain ⟨i⟩ := hι
      refine ⟨i,smul_ne_zero (Real.sqrt_pos.mpr (hw i)).ne' ?_⟩
      intro hi
      have := m i
      simp [hi] at this
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans eq
      simp only [map_smul,LinearMap.smul_apply,smul_smul,Real.mul_self_sqrt (hw i).le,← e i,f]
  left
  obtain ⟨d,r,dr,b⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ s) (compact_hull hs).isClosed h
  rw [map_zero] at dr
  refine ⟨d.toLinearMap,fun x hx => ?_⟩
  have y : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hx
  have a := dr.trans (b _ (subset_convexHull ℝ s (Set.mem_image_of_mem f y)))
  simp only [f,map_smul,LinearMap.smul_apply,smul_eq_mul] at a
  exact pos_of_mul_pos_right (pos_of_mul_pos_right a (by positivity)) (by positivity)

end QINilpotent.PaperI.Transport
