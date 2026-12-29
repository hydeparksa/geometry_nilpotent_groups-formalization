module

public import QINilpotent.PaperI.NetTests.Cubic

/-! On relators the entire attained endpoint term is small. Combine its raw moment bound with the path estimate. -/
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
    {f : G → Ω → E} {S : Submodule ℝ L}

include hu P Q kill reg in
theorem relation_likely
    (h : Growth μ wordCost α (fun w ω =>
      ℓ (initial H F u p₀ π w ω) - f (wordPoint H w) ω))
    {β : ℝ} (raw : CubicBound μ S β (fun y => f (e.exp y)))
    (hs : S ≤ stratum e i 2) (pos : 0 < γ) (le : α < γ) (gap : β < γ) :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      ∀ w, Fits k ρ w → e.exp.symm (wordPoint H w) ∈ S →
        ‖ℓ (probe H (ordinary F p₀) u π b w ω)‖ ≤ ρ^γ) := by
  let W := fun w => e.exp.symm (wordPoint H w) ∈ S
  apply single_likely P hu π H Q kill ℓ reg (S := W) _ pos (max_lt le gap)
  have hc := (raw.word H hs).raise (le_max_right α β)
  have ht := (h.raise (le_max_left α β)).move (s := fun w : Subtype W => wordCost w.val)
    Subtype.val (fun _ => le_rfl)
  simpa only [sub_add_cancel] using ht.add hc

end QINilpotent.PaperI.Geometry
