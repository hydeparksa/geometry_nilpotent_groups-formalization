module

public import QINilpotent.PaperI.NetBases.Shift

/-! The deterministic first maps used for continuity and the randomly shifted maps used for moments. -/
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
variable {R M : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ A d} {p₀ : M →ₗ[ℝ] Y} (kill : ∀ x y, p₀ (d.ad x y) = 0)

include hu H
omit [IsTopologicalGroup A] [FiniteDimensional ℝ T]

omit [IsTopologicalGroup R] [FiniteDimensional ℝ M] in
theorem UniformFirst.original_lip (h : UniformFirst a (ordinary F p₀)) :
    ∃ B, ∀ ω, LipschitzWith B (original F u p₀ π ω) := by
  obtain ⟨_,lip⟩ := h.shifted_lip hu H
  exact ⟨_,fun ω => π.toContinuousLinearMap.lipschitzWith.comp (lip ω)⟩

include Q kill in
omit [FiniteDimensional ℝ Y] in
theorem UniformFirst.first_ae (h : UniformFirst a (ordinary F p₀)) (b : A) :
    ∀ᵐ ω ∂μ, movedFirst (ordinary F p₀) u π ω b = original F u p₀ π (F.shift b ω) := by
  filter_upwards [h.moved_ae hu H Q kill b] with ω hw
  exact funext fun x => congrArg π (hw x)

end QINilpotent.PaperI.Geometry
