module

public import QINilpotent.PaperI.HullEndpoint.Theorem

/-! No basing or measurability assumption on the initial quasi-isometry is needed. The unit word balls come from the given left-invariant length metrics. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Geometry

universe u
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
variable [FiniteDimensional ℝ M] {c m : ℕ} (C : CentralFiltration e c) (D : CentralFiltration d m)
variable (u : Subdivision G) (v : Subdivision H) {A E : ℝ} {f : G → H}

omit [Group G] [IsTopologicalGroup G] [IsTopologicalGroup H] [IsIsometricSMul G G] in
theorem based_metric (h : QuasiIsometry A E f) (b : H) :
    QuasiIsometry A E (fun x => b * f x) where
  factor := h.factor
  error := h.error
  upper x y := by simpa only [dist_mul_left] using h.upper x y
  lower x y := by simpa only [dist_mul_left] using h.lower x y
  dense z := by
    obtain ⟨x,hx⟩ := h.dense (b⁻¹*z)
    rw [← dist_mul_left b,mul_inv_cancel_left] at hx
    exact ⟨x,hx⟩

include C D u v in
theorem stationary_metric (h : QuasiIsometry A E f) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : Cocycle μ G d) (S : Action G (Hilbert μ)) (θ : L →ₗ[ℝ] Values M (Hilbert μ))
      (J : ℕ),
      F.Marked e S θ ∧ (∀ a, PolyMoments μ (rep (θ a))) ∧
      (∀ Q : Split D, UniformFirst e (ordinary F (Q.project 0))) ∧
      (∀ ω, WordQI (unitBall G) (unitBall H) J (originalMap F ω)) ∧ OnCompacts μ F.b ∧
      (∀ ω, F.b 1 ω = 0) ∧ F.Joint := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK⟩ := exists_nat_gt (A + E + A*E)
  exact stationary_word C D (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H)
    ((based_metric h (f 1)⁻¹).words (by simp) u v hK)

end QINilpotent.PaperI.Hull
