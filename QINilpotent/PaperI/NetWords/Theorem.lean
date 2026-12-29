module

public import QINilpotent.PaperI.NetWords.Travel

/-! Uniform control in the logarithm of the moving base and all the letters of the word. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω A T Y : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (P : CentralFiltration a n)
    {p : Ω → A → Y} [FiniteDimensional ℝ Y]
    {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {u : G →* A} (hu : Continuous u) (π : Y →ₗ[ℝ] V)
variable [IsTopologicalGroup G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (β : E →ₗ[ℝ] T) (w : E →ₗ[ℝ] (Fin k → V))

include hu H P

omit [IsIsometricSMul G G] in
theorem UniformFirst.point_control (h : UniformFirst a p) :
    Controlled (fun ω x => moved p u ω (a.exp (β x)) (wordPoint H (List.ofFn (w x)))) := by
  have t := (h.moved_control P hu (e := e)).comp ((controlled_linear β).pair
    ((controlled_point H k).comp (controlled_linear w)))
  simpa only [e.exp.apply_symm_apply] using t

theorem UniformFirst.travel_control (h : UniformFirst a p) :
    Controlled (fun ω x => e.exp.symm (travel H (movedFirst p u π ω (a.exp (β x)))
      (List.ofFn (w x)))) := by
  obtain ⟨K,hK⟩ := h.first_lip hu π H
  let f := fun ω x => movedFirst p u π ω (a.exp (β x))
  have hf : Controlled (fun ω (z : E × L) => f ω z.1 (e.exp z.2)) :=
    (h.first_control P hu π (e := e)).comp
      ((controlled_linear (β.comp (LinearMap.fst ℝ E L))).pair (controlled_linear (LinearMap.snd ℝ E L)))
  exact controlled_travel H hf (fun ω x => hK ω (a.exp (β x))) (controlled_linear w)

end QINilpotent.PaperI.Geometry
