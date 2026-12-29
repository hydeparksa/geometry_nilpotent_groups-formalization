module

public import QINilpotent.PaperI.Extension.Quotient

/-! Stratification and the two graded projections with identity first block. -/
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

theorem strata (n : ℕ) :
    (stratum e i n).map Q.space.mkQ = stratum Q.chart Q.incl n :=
  map_stratum (e := e) (d := Q.chart) (i := i) (j := Q.incl) _ LinearMap.id
    Function.surjective_id (fun _ => rfl) (fun x y => (Q.bracket x y).symm) _

theorem stratified :
    Stratified Q.chart Q.invariant_relations.descend Q.incl c where
  smooth := H.central.quotient_smooth Q.ideal Q.matches_relations
  injective := Q.injective
  scale := by
    intro r hr v
    change Q.invariant_relations.descend.δ r (Q.chart.exp (Q.space.mkQ (i v))) =
      Q.chart.exp (Q.space.mkQ (i (r • v)))
    rw [Q.exp,Q.exp,invariant.descend_apply _ hr,H.scale hr]
  total := by
    simp only [← Q.strata,← Submodule.map_iSup,H.total,Submodule.map_top,Submodule.range_mkQ]
  stop := by rw [← Q.strata,H.stop,Submodule.map_bot]

noncomputable def project : G →* G ⧸ Q.relations := QuotientGroup.mk' _

noncomputable def base : (G ⧸ Q.relations) →* N :=
  QuotientGroup.lift Q.relations Q.π Q.subker

omit [IsIsometricSMul G G] in
theorem base_project (g : G) : Q.base (Q.project g) = Q.π g := rfl

theorem project_graded : Flow.Graded Q.chart Q.incl e i Q.project LinearMap.id :=
  ⟨QuotientGroup.continuous_mk,fun _ => rfl⟩

theorem base_graded : Flow.Graded d j Q.chart Q.incl Q.base LinearMap.id :=
  ⟨(QuotientGroup.isQuotientMap_mk Q.relations).continuous_iff.mpr Q.graded.cont,Q.graded.lift⟩

end Extension

end QINilpotent.PaperI.Geometry
