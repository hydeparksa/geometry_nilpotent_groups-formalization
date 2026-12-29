module

public import QINilpotent.PaperI.MovingTests.Layers

/-! The probe used in the box argument has exactly the three readings of the deterministic comparison. -/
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

section
include hg read
omit [IsIsometricSMul X X] [IsTopologicalGroup G] [TopologicalSpace G]

theorem middle_probe (F : Cocycle μ G d) (ρ : X →* G) (ω : Ω) (b : G) (w : List V) :
    secondRead S (0 : W →ₗ[ℝ] M) q (Q.Layer 0) (probe S (ordinary F (Q.project 0)) ρ π b w ω) =
      middle Q β (Q.pr 1 (measured Q S π γ F ρ ω b w)) := by
  rw [probe,middle_read Q S hg q read,ExpChart.logHom_apply,a.exp.apply_symm_apply]
  rfl

omit [FiniteDimensional ℝ V] in
theorem top_probe (F : Cocycle μ G d) (ρ : X →* G) (ω : Ω) (b : G) (w : List V) :
    topRead S q (Q.Layer 0) (probe S (ordinary F (Q.project 0)) ρ π b w ω) =
      (LinearMap.id : M →ₗ[ℝ] M) (Q.pr 2 (measured Q S π γ F ρ ω b w)) := by
  rw [probe,top_read Q S hg q read,ExpChart.logHom_apply,a.exp.apply_symm_apply]
  rfl

end

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ M] in
include restore in
theorem off_probe (z : Q.Layer 0 × W) : offRead β π W z = 0 := by
  change z.1 - β (π z.1) = (0 : Q.Layer 0)
  rw [restore,sub_self]

include hg hc restore reg in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem first_probe (ω : Ω) (b : G) (w : List V) :
    firstRead π W (probe S (ordinary F (Q.project 0)) ρ π b w ω) =
      (π.comp (Q.project 0)) (Q.pr 0 (measured Q S π γ F ρ ω b w)) := by
  obtain ⟨K,hK⟩ := reg.first_lip hc π S
  have he (v : M) : Q.project 0 (Q.pr 0 v) = Q.project 0 v :=
    Subtype.ext (Q.pr_pr _ _)
  rw [LinearMap.comp_apply,he,measured,travel_first_block Q S hg (hK _ _)]
  simp only [firstRead,LinearMap.comp_apply,probe,LinearMap.fst_apply,movedFirst,
    moved_one,map_zero,sub_zero,restore]

end QINilpotent.PaperI.Moving
