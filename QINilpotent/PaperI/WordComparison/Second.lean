module

public import QINilpotent.PaperI.WordComparison.Image

/-! Pass to the precise second-layer codomain of the auxiliary group. -/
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
variable (t : Triple V Z) (γ : V →ₗ[ℝ] V →ₗ[ℝ] B)
    (b₂ : ∀ x y, q₂ (e.ad (i x) (i y)) = γ x y)
    (b₃ : ∀ x y z, q₃ (H.tensor.T x y z) = t.T x y z)

include b₂ b₃

noncomputable def pairProjection : L →ₗ[ℝ] pairSpace t γ :=
  (joint H q₂ q₃).codRestrict (pairSpace t γ) (joint_mem H q₂ q₃ t γ b₂ b₃)

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] in
theorem pairProjection_apply (x : L) :
    inward (pairSpace t γ) (joint H q₂ q₃ x) = pairProjection H q₂ q₃ t γ b₂ b₃ x :=
  inward_fix (pairProjection H q₂ q₃ t γ b₂ b₃ x)

omit [IsProbabilityMeasure μ] [IsTopologicalGroup R] [IsTopologicalGroup A] [IsIsometricSMul G G]
    [FiniteDimensional ℝ M] [TopologicalSpace A] in
theorem PathEstimates.second_layer {F' : Cocycle μ A d}
    {ℓ₁ : M →ₗ[ℝ] V} {ℓ₂ : M →ₗ[ℝ] B × (V →ₗ[ℝ] Z)} {q : M →ₗ[ℝ] Z} {ε : ℝ}
    (h : PathEstimates H p₀ j π q₂ q₃ F F' u ℓ₁ ℓ₂ q ε) :
    Growth μ wordCost (2-ε) (fun w ω =>
      reading H (pairProjection H q₂ q₃ t γ b₂ b₃) (original F u p₀ π) w ω -
        ((inward (pairSpace t γ)).comp ℓ₂) (wordLog H F' u w ω)) := by
  apply (h.second.linear (inward (pairSpace t γ))).congr
  intro w
  filter_upwards with ω
  simp only [map_sub]
  exact congrArg (· - inward (pairSpace t γ) (ℓ₂ (wordLog H F' u w ω)))
    (pairProjection_apply H q₂ q₃ t γ b₂ b₃ _)

end QINilpotent.PaperI.Geometry
