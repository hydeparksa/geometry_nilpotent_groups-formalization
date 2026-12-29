module

public import QINilpotent.PaperI.ExampleMetric.Metric

/-! The length metric and its left invariance. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set Filter Topology
open scoped ContDiff

open Geometry PaperII.Weak Metric
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (law : smoothLaw e)

include law

theorem open_iff (A : Set G) :
    IsOpen A ↔ ∀ x ∈ A, ∃ r > 0, ∀ y, length e (x⁻¹*y) < r → y ∈ A := by
  rw [isOpen_iff_mem_nhds]
  constructor
  · intro h x hx
    have hc : Continuous (fun v => x * e.exp v) := continuous_const.mul e.exp.continuous
    have he : (fun v => x * e.exp v) 0 ∈ A := by simpa [e.zero]
    obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (h _ he))
    obtain ⟨t,ht,hl⟩ := log_small e law hr
    refine ⟨t,ht,fun y hy => ?_⟩
    have hp := hh (mem_ball_zero_iff.mpr (hl _ hy))
    simpa only [mem_preimage,e.exp.apply_symm_apply,mul_inv_cancel_left] using hp
  intro h x hx
  obtain ⟨r,hr,hh⟩ := h x hx
  have hc : Continuous (fun y : G => ‖e.exp.symm (x⁻¹*y)‖) := by fun_prop
  have he : ‖e.exp.symm (x⁻¹*x)‖ < r := by
    simpa [e.exp.symm_apply_eq.mpr e.zero.symm] using hr
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with y hy
  exact hh _ ((length_log e _).trans_lt hy)

@[instance_reducible] noncomputable def metric : MetricSpace G :=
  MetricSpace.ofDistTopology (fun x y => length e (x⁻¹*y))
    (fun x => by rw [inv_mul_cancel,length_one])
    (fun x y => by rw [← length_inv e (x⁻¹*y),mul_inv_rev,inv_inv])
    (fun a b d => by
      simpa only [mul_assoc,mul_inv_cancel_left] using length_mul e (a⁻¹*b) (b⁻¹*d))
    (open_iff e law) (fun _ _ h => inv_mul_eq_one.mp (eq_one e law h))

theorem left : let _ := metric e law; IsIsometricSMul G G := by
  let _ := metric e law
  refine ⟨fun a => Isometry.of_dist_eq fun b d => ?_⟩
  change length e ((a*b)⁻¹*(a*d)) = length e (b⁻¹*d)
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem continuous_length : Continuous (length e) := by
  let _ := metric e law
  have he : length e = fun x => dist 1 x := by
    funext x
    change length e x = length e (1⁻¹*x)
    simp
  rw [he]
  exact continuous_const.dist continuous_id

end QINilpotent.PaperI.Examples.Paths
