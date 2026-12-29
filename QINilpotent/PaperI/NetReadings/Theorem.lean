module

public import QINilpotent.PaperI.NetReadings.Room

/-! Paper I §7, the uniform tests of le:nets on all actual words of controlled total length. -/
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
    {κ : ℝ} (hk : κ ≤ ε/20) (hp : 0 < κ)

def Passing (a : ExpChart A T) (p : Ω → A → Y) (u : G →* A) (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z) (κ ε : ℝ) (k : ℕ) (R : ℝ) (ω : Ω) :=
  ∀ b : A, ‖a.exp.symm b‖ ≤ R^(k+4) → ∀ r : ℝ, R ≤ r → r ≤ R^2 →
    PathTests H j π q₂ q₃ (fun w => probe H p u π b w ω) k (r^(1+κ)) r (ε/2)

include hu P Q kill reg h raw hs hk hp in
theorem le_nets : Nonempty (GoodSets μ (Passing H a (ordinary F p₀) u j π q₂ q₃ κ ε)) := by
  apply Likely.diagonal
  apply (net_readings P hu π H Q kill reg h raw hs).mono
  intro k
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR ω hw b hb r hr ht
  have t := scale_window hR hr ht (show κ ≤ 1 by linarith [h.small]) hp.le
  exact (hw b _ ⟨t.1,t.2,hb⟩).resize (hR.trans hr) hk hp.le le_rfl rfl

end QINilpotent.PaperI.Geometry
