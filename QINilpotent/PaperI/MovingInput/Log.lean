module

public import QINilpotent.PaperI.MovingInput.Coupled
public import QINilpotent.PaperI.NetLimits.Output
public import QINilpotent.PaperI.NetTests.Probe

/-! A uniform deterministic estimate for the normalised logarithmic error, at arbitrary basepoints. -/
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

noncomputable def increments (F : Cocycle μ G d) (ρ : X →* G) (ω : Ω) (b : G) (x : X) :=
  (originalMap F ω b)⁻¹ * originalMap F ω (b * ρ x)

omit [IsTopologicalGroup G] [TopologicalSpace G] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [MetricSpace X] in
theorem increments_first (F : Cocycle μ G d) (ρ : X →* G) (ω : Ω) (b : G) (x : X) :
    Q.project 0 (d.exp.symm (increments F ρ ω b x)) =
      moved (ordinary F (Q.project 0)) ρ ω b x := by
  rw [increments, first_difference]
  simp only [originalMap,d.exp.symm_apply_apply,moved,Geometry.ordinary]

noncomputable def measured (γ : X →* Q.Point) (F : Cocycle μ G d)
    (ρ : X →* G) (ω : Ω) (b : G) :=
  liftLog Q S γ (movedFirst (ordinary F (Q.project 0)) ρ π ω b)

include hc hg restore reg upper

theorem uniform_paths :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω b, Coupled Q S B (actualLog S d (increments F ρ ω b))
      (measured Q S π γ F ρ ω b) := by
  obtain ⟨K,hK⟩ := reg.first_lip hc π S
  obtain ⟨B,hB,h⟩ := displaced P Q S hc A
  obtain ⟨J,hJ,hj⟩ := lift_coupled Q S hg K B hB
  refine ⟨J,hJ,fun ω b => hj (hK ω b) (by simp [increments]) (fun x => ?_) ?_⟩
  · rw [increments_first,movedFirst,restore]
  · intro x w
    simpa only [increments,map_mul,mul_assoc,mul_inv_cancel_left,
      mul_inv_rev,inv_inv] using h (f := originalMap F ω) (upper ω) (b*ρ x) w

theorem scaled_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω b r, 1 ≤ r → ∀ w, wordCost w ≤ r →
      ‖Q.dil r⁻¹ (actualLog S d (increments F ρ ω b) w) -
        Q.dil r⁻¹ (measured Q S π γ F ρ ω b w)‖ ≤ B/r := by
  obtain ⟨A,-,h⟩ := uniform_paths P Q S hc hg π restore reg upper
  obtain ⟨B,hB,est⟩ := telescope S Q A
  exact ⟨B,hB,fun ω b => est (h ω b)⟩

end QINilpotent.PaperI.Moving
