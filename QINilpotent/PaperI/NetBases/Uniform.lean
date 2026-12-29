module

public import QINilpotent.PaperI.NetBases.Rebase

/-! The Lipschitz bound along each translated generator is independent of the base. Polygonal control gives a global bound. -/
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

include hu H in
omit [IsTopologicalGroup A] [FiniteDimensional ℝ T] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem UniformFirst.moved_lip (h : UniformFirst a p) :
    ∃ B, ∀ ω b, LipschitzWith B (moved p u ω b) := by
  obtain ⟨C,hC,k⟩ := h.modulus
  let T := (e.logHom a u hu).comp i.toContinuousLinearMap
  obtain ⟨B,hB⟩ := line_control (Z := Y) H (⟨C,hC⟩ * ‖T‖₊)
  refine ⟨B,fun ω b => hB _ fun x v => ?_⟩
  rw [moved,moved,dist_sub_right]
  refine (k _ _ _).trans ?_
  have eq : a.exp (T v) = u (H.horizontal.lift v) := e.exp_logHom a u hu (i v)
  rw [map_mul u,← mul_assoc b,inv_mul_cancel_left,← eq,a.exp.symm_apply_apply]
  change _ ≤ C * ‖T‖ * ‖v‖
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm v) hC

include hu H in
omit [IsTopologicalGroup A] [FiniteDimensional ℝ T] in
theorem UniformFirst.first_lip (h : UniformFirst a p) :
    ∃ B, ∀ ω b, LipschitzWith B (movedFirst p u π ω b) := by
  obtain ⟨B,hB⟩ := h.moved_lip hu H
  exact ⟨_,fun ω b => π.toContinuousLinearMap.lipschitzWith.comp (hB ω b)⟩

omit [IsTopologicalGroup A] [FiniteDimensional ℝ T] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [IsTopologicalGroup G] [IsIsometricSMul G G] [FiniteDimensional ℝ V] [NormedSpace ℝ V]
    [TopologicalSpace A] [MetricSpace G] in
theorem moved_one (p : Ω → A → Y) (u : G →* A) (ω : Ω) (b : A) :
    moved p u ω b 1 = 0 := by simp [moved]

end QINilpotent.PaperI.Geometry
