module

public import QINilpotent.PaperI.RegularHull.Jet

/-! The original jet defines the velocity in L² and the projection to the first layer has a common Lipschitz bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark Scaling Geometry
open scoped Pointwise ENNReal RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
namespace RegularHull
variable (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    (v : Subdivision H) {m : ℕ} (D : CentralFiltration d m)
variable [FiniteDimensional ℝ L]

include D in
theorem velocity :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ),
      (∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a)) ∧
      (T.data v).Velocity e θ ∧ ∀ a, PolyMoments μ (rep (θ a)) := by
  obtain ⟨θ,hθ,_⟩ := fields (fun a => (T.jet_moments a).all)
    (fun a b => ae_of_all _ fun ω => map_add (T.jet ω) a b)
    (fun t a => ae_of_all _ fun ω => map_smul (T.jet ω) t a)
  have he (a : L) := (hθ a).unique (rep_real (θ a))
  exact ⟨θ,he,fun a => (T.line_rate v D a).congr (fun _ => ae_eq_refl _)
    (ae_eq_refl _) (he a),fun a => (T.jet_moments a).congr (he a)⟩

theorem regular (Q : Split D) : UniformFirst e (ordinary (T.data v) (Q.project 0)) := by
  obtain ⟨C,hC,h⟩ := T.local_bound v D
  let A := (Q.project 0).toContinuousLinearMap
  refine ⟨fun ω => ?_, ‖A‖*C, mul_nonneg (norm_nonneg A) hC, fun ω =>
    subdivide one_pos ?_⟩
  · change Q.project 0 (T.log 1 ω) = 0
    rw [T.log_zero,map_zero]
  · intro x t ht
    change dist (Q.project 0 (T.log x ω)) (Q.project 0 (T.log (x * e.exp t) ω)) ≤ _
    rw [T.log_rule,abelian_product D (Q.project 0) Q.ordinary.kill,dist_comm,
      dist_eq_norm,add_sub_cancel_left,mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h _ _ ht) (norm_nonneg A))

end RegularHull

end QINilpotent.PaperI.Hull
