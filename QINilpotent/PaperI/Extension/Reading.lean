module

public import QINilpotent.PaperI.Extension.Strata

/-! The third stratum of the extension is detected faithfully by the given cubic map. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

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

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem cubic {x : L} (hx : x ∈ stratum e i 2) : x ∈ Q.space ↔ Q.third x = 0 := by
  rw [Q.mem,H.layer_eq hx]
  refine ⟨fun h => h.2.2,fun h => ⟨Q.ordinary _ hx h,fun v => ?_,h⟩⟩
  rw [H.second_eval,H.layer_zero (by decide : 2 ≠ 1) hx,map_zero,map_zero]

omit [IsIsometricSMul G G] in
theorem cubic_relation {x : L} (hx : x ∈ stratum e i 2) :
    Q.project (e.exp x) = 1 ↔ Q.third x = 0 :=
  (QuotientGroup.eq_one_iff _).trans ((Q.matches_relations x).trans (Q.cubic hx))

noncomputable def read : (L ⧸ Q.space) →ₗ[ℝ] Z :=
  Q.space.liftQ (Q.third.comp (H.layer 2)) fun _ hx => hx.2.2

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem read_mk (x : L) : Q.read (Q.space.mkQ x) = Q.third (H.layer 2 x) := rfl

theorem faithful {y : L ⧸ Q.space} (hy : y ∈ stratum Q.chart Q.incl 2)
    (hz : Q.read y = 0) : y = 0 := by
  rw [← Q.strata] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [Q.read_mk,H.layer_eq hx] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((Q.cubic hx).mpr hz)

theorem read_tensor (u v w : V) :
    Q.read (Q.stratified.tensor.T u v w) = Q.third (H.tensor.T u v w) := by
  have hp : H.tensor.T u v w ∈ stratum e i 2 :=
    mem_next_stratum u (mem_next_stratum v (mem_first_stratum _ _ w))
  change Q.read (Q.chart.ad (Q.space.mkQ (i u))
    (Q.chart.ad (Q.space.mkQ (i v)) (Q.space.mkQ (i w)))) = _
  rw [Q.bracket,Q.bracket,Q.read_mk,show e.ad (i u) (e.ad (i v) (i w)) = H.tensor.T u v w from rfl,
    H.layer_eq hp]

end Extension

end QINilpotent.PaperI.Geometry
