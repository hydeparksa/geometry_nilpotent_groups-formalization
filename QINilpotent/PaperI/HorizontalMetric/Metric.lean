module

public import QINilpotent.PaperI.HorizontalMetric.Short

/-! The polygonal distance is a homogeneous metric inducing precisely the original topology. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}
variable {c : ℕ} [FiniteDimensional ℝ L] [IsTopologicalGroup G]
namespace Presentation
variable (P : Presentation e i c)
variable [FiniteDimensional ℝ V]
open Metric

theorem open_iff (A : Set G) :
    IsOpen A ↔ ∀ x ∈ A, ∃ r > 0, ∀ y, P.length (x⁻¹*y) < r → y ∈ A := by
  rw [isOpen_iff_mem_nhds]
  constructor
  · intro h x hx
    have hc : Continuous (fun v => x * e.exp v) := continuous_const.mul e.exp.continuous
    have he : (fun v => x * e.exp v) 0 ∈ A := by simpa [e.zero]
    obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (h _ he))
    obtain ⟨t,ht,hl⟩ := P.log_small hr
    refine ⟨t,ht,fun y hy => ?_⟩
    have hp := hh (mem_ball_zero_iff.mpr (hl _ hy))
    simpa only [mem_preimage,e.exp.apply_symm_apply,mul_inv_cancel_left] using hp
  · intro h x hx
    obtain ⟨r,hr,hh⟩ := h x hx
    have ht : Tendsto (fun y : G => x⁻¹*y) (𝓝 x) (𝓝 1) := by
      have hk := (continuous_const.mul continuous_id : Continuous fun y : G => x⁻¹*y).tendsto x
      simp only [Pi.mul_apply,inv_mul_cancel] at hk
      exact hk
    filter_upwards [ht.eventually (P.small hr)] with y hy
    exact hh _ hy

@[instance_reducible] noncomputable def metric : MetricSpace G :=
  MetricSpace.ofDistTopology (fun x y => P.length (x⁻¹*y))
    (fun x => by rw [inv_mul_cancel,P.length_one])
    (fun x y => by rw [← P.length_inv (x⁻¹*y),mul_inv_rev,inv_inv])
    (fun a b d => by
      simpa only [mul_assoc,mul_inv_cancel_left] using P.length_mul (a⁻¹*b) (b⁻¹*d))
    P.open_iff (fun _ _ h => inv_mul_eq_one.mp (P.length_eq_zero h))

theorem left : let _ := P.metric; IsIsometricSMul G G := by
  let _ := P.metric
  refine ⟨fun a => Isometry.of_dist_eq fun b d => ?_⟩
  change P.length ((a*b)⁻¹*(a*d)) = P.length (b⁻¹*d)
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

noncomputable def dilations : let _ := P.metric; Dilations G := by
  let _ := P.metric
  exact ⟨P.δ,fun {r} hr x y => by
    change P.length ((P.δ r x)⁻¹ * P.δ r y) = r * P.length (x⁻¹*y)
    rw [← map_inv,← map_mul,P.length_scale hr]⟩

end Presentation

end QINilpotent.PaperI.Geometry
