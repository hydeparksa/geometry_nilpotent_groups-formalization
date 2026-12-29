module

public import QINilpotent.PaperI.BoxNets.Samples

/-! Faithfulness on the third layer is precisely the comparison of norms needed to pass from the given reading to the extension. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Variation

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Extension
variable {H T} (Q : Extension H T Z)
variable [IsIsometricSMul G G]

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

theorem realises : Realises H Q.stratified.tensor Q.space.mkQ := by
  intro u v w
  change _ = Q.chart.ad (Q.space.mkQ (i u)) (Q.chart.ad (Q.space.mkQ (i v)) (Q.space.mkQ (i w)))
  rw [Q.bracket,Q.bracket]
  rfl

theorem dominates : Record.Dominates H Q.third Q.space.mkQ := by
  let S := stratum Q.chart Q.incl 2
  let R := Q.read.comp S.subtype
  have inj : Function.Injective R := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x h
    exact Subtype.ext (Q.faithful x.property h)
  obtain ⟨K,_,hk⟩ := R.injective_iff_antilipschitz.mp inj
  refine ⟨K,K.coe_nonneg,fun x hx => ?_⟩
  have m : Q.space.mkQ x ∈ S := by
    rw [show S = _ from (Q.strata 2).symm]
    exact Submodule.mem_map_of_mem hx
  have g := hk.le_mul_norm (map_zero R) ⟨_,m⟩
  change ‖Q.space.mkQ x‖ ≤ (K:ℝ) * ‖Q.read (Q.space.mkQ x)‖ at g
  rwa [Q.read_mk,H.layer_eq hx] at g

theorem kills (x y v : V) (h : Q.stratified.tensor.T x y v = 0) :
    Q.third (H.tensor.T x y v) = 0 := by rw [← Q.read_tensor,h,map_zero]

end Extension

end QINilpotent.PaperI.Geometry
