module

public import QINilpotent.PaperI.WordReadings.Action

/-! The cubic law and its application at the midpoint of a word. -/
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

include hq in
omit [IsIsometricSMul G G] in
theorem cubic_product (x y : L) :
    (q.comp (H.layer 2)) (e.product (x,y)) -
        ((q.comp (H.layer 2)) x + (q.comp (H.layer 2)) y) =
      cubicTerm t (LinearMap.id.flip) (H.first x) (H.first y)
        (actionReader H q x) (actionReader H q y) := by
  simp only [LinearMap.comp_apply,H.third_product,map_add,map_smul,map_sub,cross_eval,hq,
    cubicTerm,LinearMap.flip_apply,LinearMap.id_apply,
    actionReader,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.coe_coe]
  abel

variable (F : FirstPaths K O f)
include F

theorem FirstPaths.read_defect {A : Type*} [AddCommGroup A] [Module ℝ A]
    (p : L →ₗ[ℝ] A) (w : List V) :
    ∀ᵐ ω ∂μ, let x := e.exp.symm ((cuts H O).before (lifted H f) w ω)
              let y := e.exp.symm ((cuts H O).after (lifted H f) w ω)
              (cuts H O).defect (reading H p f) w ω = p (e.product (x,y)) - (p x + p y) ∧
              H.first x = (cuts H O).before (firstPath H f) w ω ∧
              H.first y = (cuts H O).after (firstPath H f) w ω := by
  filter_upwards [F.product H w] with ω h
  refine ⟨?_,F.project H _ _,F.project H _ _⟩
  simp only [Bisection.defect,reading,ExpChart.product,h,e.exp.apply_symm_apply]
  rfl

end QINilpotent.PaperI.Geometry
