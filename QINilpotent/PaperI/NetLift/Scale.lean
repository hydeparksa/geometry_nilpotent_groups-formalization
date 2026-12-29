module

public import QINilpotent.PaperI.NetLift.Expansion

/-! Rescale each lifted segment to a based curve of Lipschitz constant at most one. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω E : Type*} [NormedAddCommGroup E] {u : Ω → E → ℝ → V}

def SegmentSpeed (u : Ω → E → ℝ → V) :=
  ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ ω x, ‖x‖ ≤ R →
    ∃ K : ℝ≥0, LipschitzWith K (u ω x) ∧ (K:ℝ) ≤ R^d

noncomputable def scaledArc (r : ℝ) (v : ℝ → V) (t : ℝ) : G := D.δ r⁻¹ (arc H v t)

structure UnitArc (r : ℝ) (v : ℝ → V) : Prop where
  lip : LipschitzWith 1 (scaledArc H r v)
  zero : scaledArc H r v 0 = 1
  proj : ∀ t, H.horizontal.p (scaledArc H r v t) = r⁻¹ • (v t - v 0)

include H in
theorem scaled_arcs (s : SegmentSpeed u) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ ω x, ‖x‖ ≤ R → UnitArc H (R^d) (u ω x) := by
  obtain ⟨C,hC⟩ := lift_bound H.horizontal
  obtain ⟨k,t⟩ := s
  refine ⟨k+1,?_⟩
  filter_upwards [t,eventually_ge_atTop (C:ℝ),eventually_gt_atTop (0:ℝ)] with R h hc hp ω x hx
  obtain ⟨K,hK,k'⟩ := h ω x hx
  have ha := arc_spec H hK
  refine ⟨LipschitzWith.of_dist_le_mul fun a b => ?_,?_,fun a => ?_⟩
  · rw [scaledArc,scaledArc,D.scale (by positivity),NNReal.coe_one,one_mul,
      inv_mul_le_iff₀ (by positivity)]
    refine ((arc_bound H hK hC).dist_le_mul a b).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [NNReal.coe_mul,pow_succ,mul_comm]
    exact mul_le_mul k' hc C.coe_nonneg (by positivity)
  · rw [scaledArc,ha.1,map_one]
  · rw [scaledArc,H.horizontal.scale (by positivity),ha.2.2]

end QINilpotent.PaperI.Geometry
