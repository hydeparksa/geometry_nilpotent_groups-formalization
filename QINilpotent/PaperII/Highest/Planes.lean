module

public import QINilpotent.PaperII.Highest.Euler

/-! Coordinates on a commuting plane and the elementary
orthonormalisation needed to transport a single direction. -/
@[expose] public section
namespace QINilpotent.PaperII.HighestSpace
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {x y : V}
open Complex

noncomputable def plane (x y : V) := Complex.reCLM.smulRight x + Complex.imCLM.smulRight y

theorem plane_apply (x y : V) (z : ℂ) : plane x y z = z.re • x + z.im • y := rfl

theorem plane_one (x y : V) : plane x y 1 = x := by simp [plane_apply]

theorem plane_I (x y : V) : plane x y I = y := by simp [plane_apply]

theorem flat (H : Stratified e D i c) (h : e.ad (i x) (i y) = 0) :
    Graph.Flat e i (plane x y) := by
  have b : e.ad (i y) (i x) = 0 := by rw [ExpChart.ad_skew H.smooth,h,neg_zero]
  intro z w
  simp [plane_apply,h,b,ExpChart.ad_self H.smooth]

theorem unit {v : V} (n : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]

theorem direction (H : Stratified e D i c) (h : LinearIndependent ℝ ![x,y])
    (b : e.ad (i x) (i y) = 0) : y ∈ Projection.directions e i := by
  have n : y ≠ 0 := (linearIndependent_fin2.mp h).1
  let a := ‖y‖⁻¹ • y
  let t := ⟪a,x⟫ * ‖y‖⁻¹
  let w := x - t • y
  have k : w ≠ 0 := sub_ne_zero.mpr (Ne.symm ((linearIndependent_fin2.mp h).2 t))
  let v := ‖w‖⁻¹ • w
  have l : ‖a‖ = 1 := unit n
  have d : ⟪a,v⟫ = 0 := by
    have r : w = x - ⟪a,x⟫ • a := by simp only [w,t,a,smul_smul]
    unfold v
    rw [real_inner_smul_right,r,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,l]
    ring
  have q : e.ad (i v) (i a) = 0 := by
    simp [v,w,a,b,ExpChart.ad_self H.smooth]
  refine ⟨plane a v,flat H (by rw [ExpChart.ad_skew H.smooth,q,neg_zero]),?_,↑‖y‖,?_⟩
  · constructor <;> simp only [plane_one,plane_I]
    · exact l
    · exact unit k
    · exact d
  simp [plane_apply,a,smul_inv_smul₀ (norm_ne_zero_iff.mpr n)]

end QINilpotent.PaperII.HighestSpace
