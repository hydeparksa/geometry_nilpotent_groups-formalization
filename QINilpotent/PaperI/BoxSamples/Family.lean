module

public import QINilpotent.PaperI.BoxSamples.Base

/-! Treat the prescribed base as part of the sample. Further centres then move inside the free group itself. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Y B Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)
variable [IsIsometricSMul G G] [FiniteDimensional ℝ Y]
variable {Ω A T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    {s : ℕ} {P : CentralFiltration a s} (X : Split P)
    {p : Ω → A → Y} {u : G →* A} {κ ε : ℝ} {D₀ : Set A}
    {H j π q₂ q₃} (S : GoodSets μ (Passing H a p u j π q₂ q₃ κ ε))
variable (hu : Continuous u) (reg : UniformFirst a p)

noncomputable def GoodSets.family (D₀ : Set A) : Family G V (Ω × A) where
  good R z := z.1 ∈ S.good R ∧ BaseRange D₀ R z.2
  p z := movedFirst p u π z.1 z.2
  K := (reg.first_lip hu π H).choose
  lip _ := (reg.first_lip hu π H).choose_spec _ _

omit [IsTopologicalGroup A] [FiniteDimensional ℝ T] in
theorem GoodSets.centre (z : Ω × A) (b : G) :
    (S.family hu reg D₀).move z b = movedFirst p u π z.1 (z.2 * u b) := by
  funext x
  change movedFirst p u π z.1 z.2 (b*x) - movedFirst p u π z.1 z.2 b = _
  rw [movedFirst,movedFirst,← map_sub,moved,moved,map_mul u,← mul_assoc,sub_sub_sub_cancel_right]
  rfl

include X in
theorem GoodSets.in_range (hD : IsCompact D₀) :
    ∀ᶠ R : ℝ in atTop, ∀ z b r, (S.family hu reg D₀).range R z b r →
      R ≤ r ∧ r ≤ R^2 ∧ z.1 ∈ S.good R ∧ ‖a.exp.symm (z.2 * u b)‖ ≤ R^(S.n R+4) := by
  filter_upwards [shifted_range H X hu hD S.grows] with R hR z b r h
  exact ⟨h.2.1,h.2.2.1,h.1.1,hR _ h.1.2 _ h.2.2.2⟩

end QINilpotent.PaperI.Geometry
