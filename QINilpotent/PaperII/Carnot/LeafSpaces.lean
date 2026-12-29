module

public import QINilpotent.Common.ClosedDirections
public import QINilpotent.PaperII.Carnot.Generation

/-! Identify the subgroups H and I in Paper II §2 with the
exponentials of the generated Lie subalgebra and Lie ideal. -/
@[expose] public section
namespace QINilpotent.PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def algebraSpan (e : ExpChart G L) (i : V →ₗ[ℝ] L) := ⨆ j, stratum e i j

variable {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}

theorem mem_algebraSpan {j : ℕ} {x : L} (h : x ∈ stratum e i j) :
    x ∈ algebraSpan e i := le_iSup (stratum e i) j h

theorem closed_algebraSpan (law : ContDiff ℝ ∞ e.product) :
    e.closedUnder (algebraSpan e i) := by
  intro x hx y hy
  unfold algebraSpan at hx hy
  induction hx using Submodule.iSup_induction' _ with
  | zero => simp
  | add x z _ _ a b => rw [map_add,add_apply]; exact Submodule.add_mem _ a b
  | mem j x hx =>
    induction hy using Submodule.iSup_induction' _ with
    | zero => simp
    | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | mem k y hy => exact mem_algebraSpan (ad_stratum law hx hy)

namespace Stratified
variable [FiniteDimensional ℝ L] (H : Stratified e D i c) (E : Submodule ℝ V)

noncomputable def leafSpace (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) :=
  algebraSpan e (i.comp E.subtype)

theorem matches_leaf : e.matches (H.horizontal.H E) (leafSpace e i E) := by
  let j := i.comp E.subtype
  let S := H.horizontal.H E
  let M := leafSpace e i E
  have closed : IsClosed (S : Set G) := (Subgroup.closure _).isClosed_topologicalClosure
  have stable : e.closedUnder M := closed_algebraSpan H.smooth
  have first (v : E) : j v ∈ e.directions S := by
    apply ExpChart.mem_directions
    intro t
    rw [← map_smul]
    exact H.horizontal.mem_H E (t • v).property
  have le : M ≤ e.directions S := iSup_le
    (stratum_le first (fun v _ hy => ExpChart.ad_directions H.smooth (first v) hy))
  have sub : S ≤ H.central.subgroup stable := by
    apply (Subgroup.closure _).topologicalClosure_minimal _ (H.central.closed stable)
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨v,hv,rfl⟩ := (H.horizontal.mem_generators E).mp hg
    exact (H.central.exp_mem stable _).mpr (mem_algebraSpan (mem_first_stratum e j ⟨v,hv⟩))
  exact fun x => ⟨fun h => (H.central.exp_mem stable _).mp (sub h),
    fun h => ExpChart.directions_exp closed (le h)⟩

noncomputable def idealSpace : Submodule ℝ L := e.directions (H.horizontal.I E)

theorem generated_ideal : e.ideal (H.idealSpace E) := by
  have : (H.horizontal.I E).Normal :=
    (Subgroup.normalClosure _).is_normal_topologicalClosure
  exact ExpChart.directions_ideal H.smooth

theorem incl_ideal {v : V} (hv : v ∈ E) : i v ∈ H.idealSpace E := by
  apply ExpChart.mem_directions
  intro t
  rw [← map_smul]
  exact H.horizontal.mem_I E (E.smul_mem t hv)

theorem ideal_minimal {M : Submodule ℝ L} (hm : e.ideal M) (first : ∀ v ∈ E, i v ∈ M) :
    H.horizontal.I E ≤ H.central.subgroup hm.closedUnder := by
  have := H.central.normal hm
  apply (Subgroup.normalClosure _).topologicalClosure_minimal _ (H.central.closed _)
  apply Subgroup.normalClosure_le_normal
  intro g hg
  obtain ⟨v,hv,rfl⟩ := (H.horizontal.mem_generators E).mp hg
  exact (H.central.exp_mem _ _).mpr (first _ hv)

theorem matches_ideal : e.matches (H.horizontal.I E) (H.idealSpace E) := by
  have sub := H.ideal_minimal E (H.generated_ideal E) (fun _ => H.incl_ideal E)
  intro x
  exact ⟨fun h => (H.central.exp_mem _ _).mp (sub h),fun h => ExpChart.directions_exp
    (Subgroup.normalClosure _).isClosed_topologicalClosure h⟩

theorem idealSpace_le {M : Submodule ℝ L} (hm : e.ideal M) (first : ∀ v ∈ E, i v ∈ M) :
    H.idealSpace E ≤ M :=
  fun _ h => (H.central.exp_mem hm.closedUnder _).mp
    (H.ideal_minimal E hm first ((H.matches_ideal E _).mpr h))

end Stratified
end QINilpotent.PaperII
