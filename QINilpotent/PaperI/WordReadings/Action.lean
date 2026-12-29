module

public import QINilpotent.PaperI.WordReadings.Short

/-! The two linear readings of second and third coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {O : Origins μ G} {f : Ω → G → V}
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (q : L →ₗ[ℝ] Z)
    {t : Triple V Z} (hq : ∀ a b d, q (H.tensor.T a b d) = t.T a b d)

noncomputable def actionReader : L →ₗ[ℝ] V →ₗ[ℝ] Z where
  toFun x := q.comp (H.second x).toLinearMap
  map_add' x y := LinearMap.ext fun v => by
    simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      add_apply]
  map_smul' r x := LinearMap.ext fun v => by
    simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      smul_apply,RingHom.id_apply]

noncomputable def reading {A : Type*} [AddCommGroup A] [Module ℝ A] (p : L →ₗ[ℝ] A)
    (f : Ω → G → V) (w : List V) (ω : Ω) := p (e.exp.symm (lifted H f w ω))

theorem FirstPaths.short_reading [IsProbabilityMeasure μ] (F : FirstPaths K O f)
    {A : Type*} [AddCommGroup A] [Module ℝ A] (p : L →ₗ[ℝ] A) :
    LocalGrowth μ (cuts H O).size (reading H p f) :=
  F.short H (fun x => p (e.exp.symm x)) fun l =>
    (l.comp p).continuous_of_finiteDimensional.comp e.exp.symm.continuous

include hq

omit [IsIsometricSMul G G] in
theorem action_product (x y : L) (v : V) :
    (actionReader H q (e.product (x,y)) - (actionReader H q x + actionReader H q y)) v =
      (1/2 : ℝ) • t.T v (H.first x) (H.first y) := by
  change q (H.second (e.product (x,y)) v) - (q (H.second x v) + q (H.second y v)) = _
  rw [H.second_product,add_apply,add_apply,smul_apply,cross_eval,map_add,map_add,map_smul,hq,
    add_sub_cancel_left]

end QINilpotent.PaperI.Geometry
