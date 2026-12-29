module

public import QINilpotent.PaperI.Extension.Reading

/-! The ordinary projection and the second and third readings separate points. -/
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

theorem layer (k : ℕ) (x : L) :
    Q.stratified.layer k (Q.space.mkQ x) = Q.space.mkQ (H.layer k x) := by
  have he (v : L) : e.logHom Q.chart Q.project Q.project_graded.cont v = Q.space.mkQ v := by
    apply Q.chart.exp.injective
    rw [e.exp_logHom,Q.exp]
    rfl
  rw [← he,← layer_map H Q.stratified Q.project_graded,he]

theorem read_second (x : G) (v : V) :
    Q.read (Q.stratified.truncation.w (Q.project x) v) = Q.third (H.truncation.w x v) := by
  have hm : H.truncation.w x v ∈ stratum e i 2 :=
    mem_next_stratum v (H.layer_mem 1 (e.exp.symm x))
  change Q.read (Q.chart.ad (Q.space.mkQ (i v))
    (Q.stratified.layer 1 (Q.space.mkQ (e.exp.symm x)))) = _
  rw [Q.layer,Q.bracket,Q.read_mk]
  exact congrArg Q.third (H.layer_eq hm)

theorem read_third (x : G) :
    Q.read (Q.stratified.truncation.z (Q.project x)) = Q.third (H.truncation.z x) := by
  change Q.read (Q.stratified.layer 2 (Q.space.mkQ (e.exp.symm x))) = _
  rw [Q.layer,Q.read_mk,H.layer_eq (H.layer_mem _ _)]
  rfl

theorem separate (x : G ⧸ Q.relations) (hx : Q.base x = 1)
    (hw : Q.stratified.truncation.w x = 0) (hz : Q.stratified.truncation.z x = 0) : x = 1 := by
  obtain ⟨g,rfl⟩ := graded_onto Q.stratified Q.project_graded Function.surjective_id x
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← Q.matches_relations.log,Q.mem,e.exp.apply_symm_apply]
  refine ⟨hx,fun v => ?_,?_⟩
  · change Q.third (H.truncation.w g v) = 0
    rw [← Q.read_second,hw]
    exact map_zero _
  · change Q.third (H.truncation.z g) = 0
    rw [← Q.read_third,hz,map_zero]

end Extension

end QINilpotent.PaperI.Geometry
