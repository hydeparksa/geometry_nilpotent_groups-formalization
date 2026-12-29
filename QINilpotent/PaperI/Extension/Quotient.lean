module

public import QINilpotent.PaperI.Extension.Ideal

/-! The group and Lie algebra of the extension in exponential coordinates. -/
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

noncomputable def relations : Subgroup G := H.central.subgroup Q.ideal.closedUnder

theorem normal : Q.relations.Normal := H.central.normal Q.ideal
theorem closed : IsClosed (Q.relations : Set G) := H.central.closed Q.ideal.closedUnder

attribute [instance] normal closed

theorem matches_relations : e.matches Q.relations Q.space := H.central.exp_mem Q.ideal.closedUnder

theorem invariant_relations : invariant D Q.relations := by
  apply H.generates.invariant
  intro r hr x hx
  rw [← Q.matches_relations.log,Stratified.log_scale hr]
  exact Q.stable hr ((Q.matches_relations.log x).mpr hx)

theorem subker : Q.relations ≤ Q.π.ker := by
  intro g hg
  have he := ((Q.mem _).mp ((Q.matches_relations.log _).mpr hg)).1
  rwa [e.exp.apply_symm_apply] at he

attribute [local instance] Submodule.isClosed_of_finiteDimensional

noncomputable def chart : ExpChart (G ⧸ Q.relations) (L ⧸ Q.space) :=
  H.central.quotient Q.ideal Q.matches_relations

noncomputable def incl : V →ₗ[ℝ] (L ⧸ Q.space) := Q.space.mkQ.comp i

theorem injective : Function.Injective Q.incl := by
  intro v w he
  have hm : i v - i w ∈ Q.space := (Submodule.Quotient.eq _).mp he
  have hz := Q.zero_first hm
  rwa [map_sub,H.first_incl,H.first_incl,sub_eq_zero] at hz

theorem exp (x : L) : Q.chart.exp (Q.space.mkQ x) = (e.exp x : G ⧸ Q.relations) := rfl

theorem bracket (x y : L) :
    Q.chart.ad (Q.space.mkQ x) (Q.space.mkQ y) = Q.space.mkQ (e.ad x y) :=
  H.central.quotient_ad Q.ideal Q.matches_relations x y

end Extension

end QINilpotent.PaperI.Geometry
