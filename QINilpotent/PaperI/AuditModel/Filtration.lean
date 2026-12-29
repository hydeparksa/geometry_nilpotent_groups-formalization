module

public import QINilpotent.PaperI.CutFlow.Nilpotent
public import QINilpotent.Common.ClosedDirections

/-! Recover a central filtration directly from nilpotence of the group. Taking closures avoids any preliminary result on closedness of the lower central subgroups. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace Pointwise
open scoped ContDiff commutatorElement
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Subgroup G} {x y : L}

omit [FiniteDimensional ℝ L] in
theorem comm_closure (g : G) {h : G} (m : h ∈ S.topologicalClosure) :
    ⁅g,h⁆ ∈ (⁅S,(⊤ : Subgroup G)⁆).topologicalClosure := by
  rw [Subgroup.commutator_comm]
  have p : MapsTo (fun z => g * z * g⁻¹ * z⁻¹) (S : Set G) (⁅(⊤ : Subgroup G),S⁆ : Subgroup G) :=
    fun _ a => Subgroup.commutator_mem_commutator (Subgroup.mem_top _) a
  exact p.closure (by fun_prop) m

omit [FiniteDimensional ℝ L] in
theorem comm_direction (g : G) (m : y ∈ e.directions S.topologicalClosure) :
    e.Ad g y - y ∈ e.directions (⁅S,(⊤ : Subgroup G)⁆).topologicalClosure := by
  apply e.mem_directions
  intro t
  rw [sub_eq_add_neg,smul_add]
  apply (Subgroup.isClosed_topologicalClosure _).mem_of_tendsto (e.trotter _ _)
  apply Eventually.of_forall
  intro n
  apply Subgroup.pow_mem
  rw [smul_smul,smul_smul,smul_neg,← map_smul,e.exp_Ad,e.neg]
  exact comm_closure g (ExpChart.directions_line (Subgroup.isClosed_topologicalClosure _) m _)

theorem bracket_direction (law : ContDiff ℝ ∞ e.product) (x : L)
    (m : y ∈ e.directions S.topologicalClosure) :
    e.ad x y ∈ e.directions (⁅S,(⊤ : Subgroup G)⁆).topologicalClosure := by
  apply (e.directions _).isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp (ExpChart.ad_deriv_apply law x y))
  apply Eventually.of_forall
  intro t
  rw [zero_add,zero_smul,e.zero,e.Ad_one]
  exact Submodule.smul_mem _ _ (comm_direction _ m)

noncomputable def groupFiltration (law : ContDiff ℝ ∞ e.product) [Group.IsNilpotent G] :
    CentralFiltration e (Group.nilpotencyClass G) where
  smooth := law
  stage n := e.directions ((⊤ : Subgroup G).lowerCentralSeries n).topologicalClosure
  start := top_unique fun _ _ => e.mem_directions _ fun _ =>
    Subgroup.le_topologicalClosure _ (Subgroup.mem_top _)
  stop := by
    let _ := e.exp.t2Space
    rw [Subgroup.lowerCentralSeries_nilpotencyClass]
    have z : (⊥ : Subgroup G).topologicalClosure ≤ ⊥ :=
      Subgroup.topologicalClosure_minimal _ le_rfl (show IsClosed ({1} : Set G) from isClosed_singleton)
    refine bot_unique fun x m => (Submodule.mem_bot ℝ).mpr (e.exp.injective ?_)
    rw [e.zero]
    exact Subgroup.mem_bot.mp (z (ExpChart.directions_exp (Subgroup.isClosed_topologicalClosure _) m))
  nested := by
    intro n k h
    apply Submodule.span_mono
    exact fun _ a t => Subgroup.topologicalClosure_mono
      ((⊤ : Subgroup G).lowerCentralSeries_antitone h) (a t)
  lower := fun x _ _ m => bracket_direction law x m

theorem filtration_iff (law : ContDiff ℝ ∞ e.product) :
    (∃ c, Nonempty (CentralFiltration e c)) ↔ Group.IsNilpotent G := by
  constructor
  · rintro ⟨_,⟨C⟩⟩
    exact Cuts.nilpotent C
  intro h
  exact ⟨_,⟨groupFiltration law⟩⟩

end QINilpotent.PaperI.Scaling
