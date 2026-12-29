module

public import QINilpotent.PaperI.NetReadings.Higher

/-! All readings hold simultaneously. The admissibility conditions concern only the resulting words and the actual endpoints. -/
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
variable {B Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {j : V →ₗ[ℝ] Y} {q₂ : L →ₗ[ℝ] B} {q₃ : L →ₗ[ℝ] Z}
    {ℓ₁ : M →ₗ[ℝ] V} {ℓ₂ : M →ₗ[ℝ] B × (V →ₗ[ℝ] Z)} {q : M →ₗ[ℝ] Z}
    [IsFiniteMeasure μ] {F' : Cocycle μ A d} {ε : ℝ} {s : ℕ}
    (reg : UniformFirst a (ordinary F p₀))
    (h : PathEstimates H p₀ j π q₂ q₃ F F' u ℓ₁ ℓ₂ q ε)
    (raw : RelatorPowers e (relators e i q₃) s F' u ℓ₁ ℓ₂ q)
    (hs : s = 3 ∨ s = 4)

include P hu Q kill reg h raw hs in
theorem net_readings :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      PathTests H j π q₂ q₃ (fun w => probe H (ordinary F p₀) u π b w ω) k ρ ρ (3*ε/4)) := by
  have t := (net_off P hu π H Q kill reg h).and
    ((net_first P hu π H Q kill reg h raw hs).and
      ((net_second P hu π H Q kill reg h raw hs).and (net_top P hu π H Q kill reg h raw hs)))
  apply t.mono
  intro k
  filter_upwards with R ω hw b ρ hb
  exact ⟨hw.1 b ρ hb,hw.2.1 b ρ hb,hw.2.2.1 b ρ hb,hw.2.2.2 b ρ hb⟩

end QINilpotent.PaperI.Geometry
