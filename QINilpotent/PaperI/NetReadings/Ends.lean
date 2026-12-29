module

public import QINilpotent.PaperI.NetReadings.Fields

/-! Uniform off-subspace and first-coordinate tests. -/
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

include P hu Q kill reg h
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ Z]

theorem net_off :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      ∀ w, Fits k ρ w → ‖offRead j π L (probe H (ordinary F p₀) u π b w ω)‖ ≤ ρ^(1-3*ε/4)) := by
  exact plain_likely P hu π H Q kill (offRead j π L) reg (α := 1-ε) h.off
    (by linarith [h.small]) (by linarith [h.pos])

include raw hs in
theorem net_first :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      Checks H (relators e i q₃) (fun w => firstRead π L (probe H (ordinary F p₀) u π b w ω))
        k ρ (ρ^(1-3*ε/4))) := by
  refine output_likely P hu π H Q kill (firstRead π L) reg (α := 1-ε)
    (f := fun g ω => ℓ₁ (F'.b (u g) ω)) h.first raw.first inf_le_left
    (by linarith [h.small]) (by linarith [h.pos]) ?_
  rcases hs with rfl|rfl <;> norm_num <;> linarith [h.small]

end QINilpotent.PaperI.Geometry
