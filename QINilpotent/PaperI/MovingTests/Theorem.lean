module

public import QINilpotent.PaperI.MovingTests.Readings
public import QINilpotent.PaperI.NetReadings.Theorem

/-! The tests for the ordinary tensor pass at every basepoint and for all words once the radius is large enough. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (π : Q.Layer 0 →ₗ[ℝ] V) (restore : ∀ v, β (π v) = v)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Cocycle μ G d}
    (reg : UniformFirst e (ordinary F (Q.project 0))) {A : ℝ≥0}
    (upper : ∀ ω x y, Controls P Q A (x⁻¹*y)
      ((originalMap F ω x)⁻¹ * originalMap F ω y))
variable (Φ : Identification P Q)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (β v).val)
variable (q : W →ₗ[ℝ] M)
    (read : ∀ x ∈ stratum a i 2, q x = a.logHom Q.chart γ hg.cont x)

include hc hg restore reg upper mark read

theorem deterministic_tests :
    ∀ᶠ r : ℝ in atTop, ∀ b k ω,
      PathTests S β π (0 : W →ₗ[ℝ] M) q
        (fun w => (probe S (ordinary F (Q.project 0)) ρ π b w ω)) k r r (3*(1/5)/4) := by
  obtain ⟨B,-,h⟩ := normal_checks P Q S hc hg π restore reg upper Φ mark q read
  filter_upwards [eventually_ge_atTop (1:ℝ),
    projected_checks Q S (π.comp (Q.project 0)) 0 B,
    projected_checks Q S (middle Q β) 1 B,
    projected_checks Q S (LinearMap.id : M →ₗ[ℝ] M) 2 B] with r hr h₁ h₂ h₃ b k ω
  have g := h ω b r hr k
  constructor
  · intro w hw
    rw [off_probe Q π restore]
    have := zero_lt_one.trans_le hr
    rw [norm_zero]
    positivity
  · simp_rw [first_probe Q S hc hg π restore reg]
    convert h₁ g using 1
    norm_num
  · simp_rw [middle_probe Q S hg π q read]
    convert h₂ g using 1
    norm_num
  · simp_rw [top_probe Q S hg π q read]
    convert h₃ g using 1
    norm_num

end QINilpotent.PaperI.Moving
