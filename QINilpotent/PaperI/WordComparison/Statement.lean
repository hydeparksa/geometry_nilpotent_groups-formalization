module

public import QINilpotent.PaperI.WordFirst.Adjust

/-! The four path estimates, with one saving and constants uniform over all words. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {u : G →* A} (hu : Continuous u)
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (p₀ : M →ₗ[ℝ] Y) (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    {Z B : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup B] [Module ℝ B]
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)

structure PathEstimates (F F' : Cocycle μ A d) (u : G →* A)
    (ℓ₁ : M →ₗ[ℝ] V) (ℓ₂ : M →ₗ[ℝ] B × (V →ₗ[ℝ] Z)) (q : M →ₗ[ℝ] Z) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/5
  off : Growth μ wordCost (1-ε) (fun w ω =>
    p₀ (wordLog H F u w ω) - j (π (p₀ (wordLog H F u w ω))))
  first : Growth μ wordCost (1-ε) (fun w ω =>
    firstPath H (original F u p₀ π) w ω - ℓ₁ (wordLog H F' u w ω))
  second : Growth μ wordCost (2-ε) (fun w ω =>
    (reading H (q₂.comp (H.layer 1)) (original F u p₀ π) w ω,
      reading H (actionReader H q₃) (original F u p₀ π) w ω) - ℓ₂ (wordLog H F' u w ω))
  top : Growth μ wordCost (3-ε) (fun w ω =>
    reading H (q₃.comp (H.layer 2)) (original F u p₀ π) w ω - q (wordLog H F' u w ω))

end QINilpotent.PaperI.Geometry
