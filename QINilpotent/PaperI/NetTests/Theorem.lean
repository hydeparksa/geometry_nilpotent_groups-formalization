module

public import QINilpotent.PaperI.NetTests.Law

/-! Any power saving for the initial readings holds uniformly with a slightly smaller saving outside the stretched exponential exceptional sets. -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : List V → List V → Prop} (ℓ ℓ' : Y × L →ₗ[ℝ] E)
    {α γ : ℝ} (reg : UniformFirst a (ordinary F p₀)) [IsFiniteMeasure μ]

structure WindowTest (a : ExpChart A T) (k : ℕ) (R : ℝ) (b : A) (ρ : ℝ) : Prop where
  low : R ≤ ρ
  high : ρ ≤ R^4
  base : ‖a.exp.symm b‖ ≤ R^(k+4)

def Fits (k : ℕ) (ρ : ℝ) (w : List V) := w.length ≤ k ∧ wordCost w ≤ ρ

include hu P Q kill reg in
theorem test_likely (h : Growth μ WordTest.r (I := WordTest A W) α (fun z ω =>
      ℓ (initial H F u p₀ π z.w ω) - ℓ' (initial H F u p₀ π z.v ω))) (pos : 0 < γ) (le : α < γ) :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ → ∀ w v, Fits k ρ w → Fits k ρ v →
      W w v → ‖ℓ (probe H (ordinary F p₀) u π b w ω) -
        ℓ' (probe H (ordinary F p₀) u π b v ω)‖ ≤ ρ^γ) := by
  have t := test_growth hu π H Q kill ℓ ℓ' reg h
  have n := reg.test_nets P hu π H (W := W) ℓ ℓ'
  apply (on_nets t n pos le).mono
  intro k
  filter_upwards with R ω hw b ρ hb w v h₁ h₂ h₃
  exact hw ⟨ρ,b,w,v,h₁.2,h₂.2,h₃⟩ ⟨hb.low,hb.high,hb.base,h₁.1,h₂.1⟩

end QINilpotent.PaperI.Geometry
