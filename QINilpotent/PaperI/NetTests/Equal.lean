module

public import QINilpotent.PaperI.NetTests.Single

/-! At equal free endpoints the attained terms cancel before the use of Markov's inequality. -/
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
    {f : G → Ω → E}

include hu P Q kill reg

theorem equal_likely (h : Growth μ wordCost α (fun w ω =>
    ℓ (initial H F u p₀ π w ω) - f (wordPoint H w) ω)) (pos : 0 < γ) (le : α < γ) :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ → ∀ w v, Fits k ρ w → Fits k ρ v →
      wordPoint H w = wordPoint H v → ‖ℓ (probe H (ordinary F p₀) u π b w ω) -
        ℓ (probe H (ordinary F p₀) u π b v ω)‖ ≤ ρ^γ) := by
  let W := fun w v => wordPoint H w = wordPoint H v
  apply test_likely P hu π H Q kill ℓ ℓ reg (W := W) _ pos le
  have t := h.move (s := WordTest.r) (fun z : WordTest A W => z.w) (fun z => z.left)
  have s := h.move (s := WordTest.r) (fun z : WordTest A W => z.v) (fun z => z.right)
  apply (t.sub s).congr
  exact fun z => Eventually.of_forall fun ω => by
    simp only [show wordPoint H z.w = wordPoint H z.v from z.valid,sub_sub_sub_cancel_right]

theorem plain_likely
    (h : Growth μ wordCost α (fun w ω => ℓ (initial H F u p₀ π w ω)))
    (pos : 0 < γ) (le : α < γ) :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      ∀ w, Fits k ρ w → ‖ℓ (probe H (ordinary F p₀) u π b w ω)‖ ≤ ρ^γ) := by
  have t := h.move (s := fun w : {w : List V // True} => wordCost w.val)
    Subtype.val (fun _ => le_rfl)
  apply (single_likely P hu π H Q kill ℓ reg (S := fun _ => True) t pos le).mono
  exact fun _ => Eventually.of_forall fun _ _ g b ρ hb w hw => g b ρ hb w hw trivial

end QINilpotent.PaperI.Geometry
