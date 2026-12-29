module

public import QINilpotent.PaperII.Relation.Smooth

/-! The coefficient needed for approximating a source
coordinate by smooth functions on the target has equal input and
output weights. We can therefore use the local bounds and pointwise
convergence of the smooth means. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}

noncomputable def coordinate (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :=
  ξ ∘ H.horizontal.p

omit [FiniteDimensional ℝ V] in
theorem coordinate_smooth (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :
    smooth e (coordinate H ξ) := by
  have eq : coordinate H ξ ∘ e.exp = hor H ξ := by
    funext x
    change ξ (H.first (e.exp.symm (e.exp x))) = _
    rw [e.exp.symm_apply_apply]
    rfl
  rw [smooth,eq]
  exact (hor H ξ).contDiff

omit [FiniteDimensional ℝ V] in
theorem coordinate_gradient (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) (x : G) :
    gradient e (coordinate H ξ) x = hor H ξ := by
  have eq : (fun y => coordinate H ξ (x * e.exp y)) =
      (fun y => coordinate H ξ x + hor H ξ y) := by
    funext y
    rw [coordinate,Function.comp_apply,H.horizontal.add,map_add]
    change _ + ξ (H.first (e.exp.symm (e.exp y))) = _
    rw [e.exp.symm_apply_apply]
    rfl
  rw [gradient,eq]
  exact ((hor H ξ).hasFDerivAt.const_add _).fderiv

noncomputable def coeff (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ)
    (p : G × G × (L →L[ℝ] L)) := ξ.comp (block H p.2.2)

theorem coeff_cont (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :
    Continuous (coeff H ξ) := by
  unfold coeff block
  fun_prop

theorem coeff_weight (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :
    pullbackWeight e D 0 0 (coeff H ξ) := by
  intro r hr A P hp x y
  rw [pow_zero,one_smul,one_smul]
  apply ContinuousLinearMap.ext
  intro v
  have t := hp (i v)
  rw [H.linear_first hr,map_smul] at t
  have k := congrArg H.first t
  rw [H.first_scale hr,map_smul] at k
  exact congrArg ξ (smul_right_injective _ hr.ne' k).symm

theorem smooth_coord (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) {F : G → G}
    (h : smoothMap e F) :
    diff i e (coordinate H ξ ∘ F) = smoothValue e (coeff H ξ) F := by
  funext x
  rw [diff,h.chain H.smooth (coordinate_smooth H ξ),coordinate_gradient]
  rfl

end QINilpotent.PaperII.Relation
