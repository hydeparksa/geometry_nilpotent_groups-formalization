module

public import QINilpotent.PaperI.AuditModel.Filtration
public import QINilpotent.PaperI.MarkSmall.Filtration
public import Mathlib.Analysis.Convex.Contractible

/-! Nilpotence as a group and nilpotence of the Lie algebra agree in exponential coordinates. A global exponential chart also contracts the group to a point. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped ContDiff commutatorElement
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Subgroup G} {x y : L}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem contractible_chart (e : ExpChart G L) : ContractibleSpace G :=
  e.exp.symm.contractibleSpace

theorem nilpotence_iff (law : ContDiff ℝ ∞ e.product) :
    let _ := ExpChart.lieRing law
    Group.IsNilpotent G ↔ LieModule.IsNilpotent L L := by
  let _ := ExpChart.lieRing law
  let _ := ExpChart.lieAlgebra law
  intro _
  constructor
  · intro h
    exact Mark.nilpotence (groupFiltration law)
  intro h
  obtain ⟨c,k⟩ := (LieModule.isNilpotent_iff ℝ L L).mp h
  let C : CentralFiltration e c := {
    smooth := law
    stage i := (layer L i).toSubmodule
    start := rfl
    stop := by rw [layer,k,LieSubmodule.bot_toSubmodule]
    nested := fun _ _ n _ m => LieModule.antitone_lowerCentralSeries ℝ L L n m
    lower := by
      intro x i y m
      rw [layer,LieModule.lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
      exact Submodule.subset_span ⟨x,LieSubmodule.mem_top x,y,m,rfl⟩ }
  exact Cuts.nilpotent C

end QINilpotent.PaperI.Scaling
