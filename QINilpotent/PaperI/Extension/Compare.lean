module

public import QINilpotent.PaperI.Extension.Separation

/-! Two free endpoints give the same point in the extension exactly when the three readings agree. -/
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

omit [IsIsometricSMul G G] in
theorem project_eq (x y : G) : Q.project x = Q.project y ↔
    Q.π x = Q.π y ∧
    (∀ v, Q.third (H.truncation.w x v) = Q.third (H.truncation.w y v)) ∧
    Q.third (H.truncation.z x) = Q.third (H.truncation.z y) := by
  have he : Q.project x = Q.project y ↔ e.exp.symm x - e.exp.symm y ∈ Q.space := by
    have hh := H.central.exp_quotient_eq Q.ideal Q.matches_relations
      (e.exp.symm x) (e.exp.symm y)
    rw [e.exp.apply_symm_apply,e.exp.apply_symm_apply] at hh
    exact hh.trans (Submodule.Quotient.eq _)
  rw [he]
  have hπ : e.logHom d Q.π Q.graded.cont (e.exp.symm x - e.exp.symm y) = 0 ↔
      Q.π x = Q.π y := by
    rw [map_sub,sub_eq_zero,← d.exp.injective.eq_iff,e.exp_logHom,e.exp_logHom,
      e.exp.apply_symm_apply,e.exp.apply_symm_apply]
  change (_ ∧ (∀ v, Q.third (H.second (e.exp.symm x - e.exp.symm y) v) = 0) ∧
    Q.third (H.layer 2 (e.exp.symm x - e.exp.symm y)) = 0) ↔ _
  rw [hπ]
  simp only [map_sub,sub_apply,sub_eq_zero]
  rfl

end Extension

end QINilpotent.PaperI.Geometry
