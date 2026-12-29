module

public import QINilpotent.PaperI.NetReadings.Checks

/-! Combine the tests at equal and cubic endpoints for one reading and one exponent. -/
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
theorem output_likely
    (h : Growth μ wordCost α (fun w ω =>
      ℓ (initial H F u p₀ π w ω) - f (wordPoint H w) ω))
    {β : ℝ} (raw : CubicBound μ S β (fun y => f (e.exp y)))
    (hs : S ≤ stratum e i 2) (pos : 0 < γ) (le : α < γ) (gap : β < γ) :
    Likely μ (fun k R ω => ∀ b ρ, WindowTest a k R b ρ →
      Checks H S (fun w => ℓ (probe H (ordinary F p₀) u π b w ω)) k ρ (ρ^γ)) := by
  have he := equal_likely P hu π H Q kill ℓ reg h pos le
  have hr := relation_likely P hu π H Q kill ℓ reg h raw hs pos le gap
  apply (he.and hr).mono
  exact fun _ => Eventually.of_forall fun _ _ z b ρ hb => ⟨z.1 b ρ hb,z.2 b ρ hb⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem CubicBound.linear {U : Type*} [AddCommGroup U] [Module ℝ U] {x : L → Ω → U}
    (h : CubicBound μ S α x) (q : U →ₗ[ℝ] E) :
    CubicBound μ S α (fun y ω => q (x y ω)) :=
  ⟨fun l => h.all (l.comp q),fun l => h.estimate (l.comp q)⟩

end QINilpotent.PaperI.Geometry
