module

public import QINilpotent.PaperI.NetTests.Theorem

/-! One-word tests are the special case where the second reading is zero. -/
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

include hu P Q kill reg in
theorem single_likely {S : List V → Prop}
    (h : Growth μ (fun w : Subtype S => wordCost w.val) α
      (fun w ω => ℓ (initial H F u p₀ π w.val ω))) (pos : 0 < γ) (le : α < γ) :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      ∀ w, Fits k ρ w → S w → ‖ℓ (probe H (ordinary F p₀) u π b w ω)‖ ≤ ρ^γ) := by
  let W := fun w (_ : List V) => S w
  have t := h.move (s := WordTest.r) (fun z : WordTest A W => ⟨z.w,z.valid⟩) (fun z => z.left)
  have he : Growth μ WordTest.r (I := WordTest A W) α (fun z ω =>
      ℓ (initial H F u p₀ π z.w ω) - (0 : Y × L →ₗ[ℝ] E) (initial H F u p₀ π z.v ω)) := by
    simpa only [LinearMap.zero_apply,sub_zero] using t
  apply (test_likely P hu π H Q kill ℓ 0 reg he pos le).mono
  intro k
  filter_upwards with R ω hw b ρ hb w h₁ hs
  have h₂ : Fits k ρ ([] : List V) := ⟨Nat.zero_le _,(cost_nonneg w).trans h₁.2⟩
  simpa only [LinearMap.zero_apply,sub_zero] using hw b ρ hb w [] h₁ h₂ hs

end QINilpotent.PaperI.Geometry
