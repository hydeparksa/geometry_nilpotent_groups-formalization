module

public import QINilpotent.Common.ManifoldLift.Theorem
public import QINilpotent.PaperI.AuditRiemannian.Exponential
public import QINilpotent.PaperI.AuditRiemannian.Metric
public import QINilpotent.PaperI.CoarseMetric.Metric

/-! Paper I §1. The original smooth group admits a compatible left
invariant Riemannian distance. The coarse density radius of a map
can be chosen independently of its additive error. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set Scaling Bundle Manifold
open scoped ContDiff Manifold

def QuasiIsometryFor {G H : Type*} (d : G → G → ℝ) (ρ : H → H → ℝ) (f : G → H) : Prop :=
  (∃ R : ℝ, 0 ≤ R ∧ ∀ z, ∃ x, ρ z (f x) ≤ R) ∧
  ∃ K c : ℝ, 1 ≤ K ∧ 0 ≤ c ∧ ∀ x y,
    K⁻¹ * d x y - c ≤ ρ (f x) (f y) ∧ ρ (f x) (f y) ≤ K * d x y + c

theorem quasi_iff {G H : Type*} [MetricSpace G] [MetricSpace H] (f : G → H) :
    QuasiIsometryFor dist dist f ↔ ∃ K c : ℝ, QuasiIsometry K c f := by
  constructor
  · rintro ⟨⟨R,_,d⟩,K,c,k,z,b⟩
    exact ⟨K,max c R,k,z.trans (le_max_left _ _),
      fun x y => (b x y).2.trans (add_le_add_right (le_max_left _ _) _),
      fun x y => (sub_le_sub_left (le_max_left _ _) _).trans (b x y).1,fun v => by
        obtain ⟨x,h⟩ := d v
        exact ⟨x,h.trans (le_max_right _ _)⟩⟩
  rintro ⟨K,c,h⟩
  exact ⟨⟨c,h.error,h.dense⟩,K,c,h.factor,h.error,fun x y => ⟨h.lower x y,h.upper x y⟩⟩

section
variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]

noncomputable def euclideanChart :
    Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,EuclideanSpace ℝ (Fin (finrank ℝ E)))
      G (EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ := by
  apply Classical.choice
  obtain ⟨e,a,b⟩ := SmoothExp.chart_of_nilpotent E G
  let L : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) G E ∞ := ⟨e.exp.symm.toEquiv,b,a⟩
  let c : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := Riemann.euclidean
  exact ⟨L.trans ⟨c.toLinearEquiv.toEquiv,c.contDiff.contMDiff,c.symm.contDiff.contMDiff⟩⟩

@[instance_reducible] noncomputable def chosenMetric : MetricSpace G :=
  Riemann.metric (euclideanChart E G)

@[instance_reducible] noncomputable def chosenBundle :
    RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x) :=
  Riemann.bundle (euclideanChart E G)

noncomputable def chosenDistance : G → G → ℝ :=
  let _ := chosenMetric E G
  dist

theorem chosen_geometry :
    let _ := chosenMetric E G
    let _ := chosenBundle E G
    IsIsometricSMul G G ∧ IsRiemannianManifold 𝓘(ℝ,E) G ∧
      IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : G => TangentSpace 𝓘(ℝ,E) x) :=
  ⟨Riemann.left (euclideanChart E G),Riemann.realised (euclideanChart E G),
    Riemann.smooth_bundle (euclideanChart E G)⟩

open Examples.Paths in
private theorem chosen_polygon (A : Exponential 𝓘(ℝ,E) G E) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x y, length A.chart (x⁻¹*y) ≤ B * chosenDistance E G x y ∧
                               chosenDistance E G x y ≤ B * length A.chart (x⁻¹*y) := by
  let _ := chosenMetric E G
  let _ := chosenBundle E G
  obtain ⟨_,_,_⟩ := chosen_geometry E G
  have := Riemann.continuous_bundle (euclideanChart E G)
  obtain ⟨B,h⟩ := compare_riemannian A.chart 𝓘(ℝ,E) A
  exact ⟨B,h.unit,fun x y => ⟨h.lower x y,h.upper x y⟩⟩

end

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] [IsIsometricSMul G G]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) G]
    [IsContinuousRiemannianBundle E (fun x : G => TangentSpace 𝓘(ℝ,E) x)]

/-- The identity on the original manifold is bilipschitz from any given
left invariant Riemannian distance to the chosen one. -/
theorem compare_chosen :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y, K⁻¹ * dist x y ≤ chosenDistance E G x y ∧
                               chosenDistance E G x y ≤ K * dist x y := by
  obtain ⟨e,a,b⟩ := SmoothExp.chart_of_nilpotent E G
  let A : Exponential 𝓘(ℝ,E) G E := ⟨⟨e.exp.toEquiv,a,b⟩,e.line⟩
  obtain ⟨B,h⟩ := Examples.Paths.compare_riemannian A.chart 𝓘(ℝ,E) A
  obtain ⟨C,c,p⟩ := chosen_polygon E G A
  have k := one_le_mul_of_one_le_of_one_le h.unit c
  refine ⟨B*C,k,fun x y => ⟨?_,?_⟩⟩
  · rw [inv_mul_le_iff₀ (one_pos.trans_le k),mul_assoc]
    exact (h.upper _ _).trans (mul_le_mul_of_nonneg_left (p x y |>.1) (zero_le_one.trans h.unit))
  · rw [mul_comm B,mul_assoc]
    exact (p x y |>.2).trans (mul_le_mul_of_nonneg_left (h.lower _ _) (zero_le_one.trans c))

end QINilpotent.PaperI.Main
