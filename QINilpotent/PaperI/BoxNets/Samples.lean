module

public import QINilpotent.PaperI.BoxNets.Uniform

/-! The original good sets supply the probes, including the additional free centre of a first crossing. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Variation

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
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : Triple V E} {f : Flag.Frame τ ι} {U : Substitution H} {Q : Set G} {σ C : ℝ}
    (z : ∀ n : ℕ, Record f (S.family hu reg D₀) U Q κ σ C n)

include X in
theorem GoodSets.probes (hD : IsCompact D₀) :
    ∀ᶠ n in atTop, ∃ a, Record.Probe (z n) j π q₂ q₃ (S.n (z n).R) (ε/2) a := by
  filter_upwards [(Record.height_large z).eventually (S.in_range X hu reg hD)] with n hn
  obtain ⟨hl,hr,hg,hb⟩ := hn _ _ _ (z n).ordinary_range
  refine ⟨_,?_,S.holds _ _ hg _ hb _ hl hr⟩
  intro w
  rw [Record.endpt,S.centre hu reg]
  rfl

include X in
theorem GoodSets.raw [Fintype ι] (hD : IsCompact D₀)
    (kill : ∀ x y v, τ.T x y v = 0 → q₃ (H.tensor.T x y v) = 0) : Record.Raw z q₃ (ε/2) :=
  Record.raw_of_probe z S.grows (S.probes X hu reg z hD) kill

end QINilpotent.PaperI.Geometry
