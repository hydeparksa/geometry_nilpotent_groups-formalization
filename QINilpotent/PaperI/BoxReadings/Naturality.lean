module

public import QINilpotent.PaperI.BoxReadings.Layers

/-! Both higher readings take values in the third stratum. In the action component a substitution also acts on the test direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)
namespace Substitution


omit [FiniteDimensional ℝ V] in
theorem log_act (A : V →ₗ[ℝ] V) (x : G) :
    e.exp.symm (U.act A x) = U.logMap A (e.exp.symm x) := by
  apply e.exp.injective
  change _ = e.exp (e.logHom e _ _ _)
  rw [e.exp.apply_symm_apply,e.exp_logHom,e.exp.apply_symm_apply]

theorem w_mem (H : Stratified e D i c) (x : G) (v : V) :
    H.truncation.w x v ∈ stratum e i 2 :=
  mem_next_stratum v (H.layer_mem 1 _)

theorem z_mem (H : Stratified e D i c) (x : G) :
    H.truncation.z x ∈ stratum e i 2 := H.layer_mem 2 _

theorem on_w (A : V →ₗ[ℝ] V) (x : G) (v : V) :
    H.truncation.w (U.act A x) (A v) = U.logMap A (H.truncation.w x v) := by
  change H.second (e.exp.symm (U.act A x)) (A v) =
    U.logMap A (H.second (e.exp.symm x) v)
  rw [U.log_act,H.second_eval,H.second_eval,U.on_layer,U.on_ad,U.on_generators]

theorem on_z (A : V →ₗ[ℝ] V) (x : G) :
    H.truncation.z (U.act A x) = U.logMap A (H.truncation.z x) := by
  change H.layer 2 (e.exp.symm (U.act A x)) = U.logMap A (H.layer 2 (e.exp.symm x))
  rw [U.log_act,U.on_layer]

end Substitution

end QINilpotent.PaperI.Geometry
