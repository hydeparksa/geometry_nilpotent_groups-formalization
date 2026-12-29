module

public import QINilpotent.PaperI.TraceFirst.Theorem

/-! A time letter exists precisely when the prescribed trace annihilates the first kernel. We allow a zero time letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}


theorem onto_mark : T.first.dualAnnihilator ≤ (derived e E.N).map E.mark := by
  let V := (derived e E.N).map E.mark
  suffices hh : V.dualCoannihilator ≤ T.first by
    change _ ≤ V
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := V)]
    exact fun _ hl => (Submodule.mem_dualAnnihilator _).mpr fun _ hx =>
      (Submodule.mem_dualAnnihilator _).mp hl _ (hh hx)
  intro x hx
  refine T.mem_first.mpr fun y z => ?_
  obtain ⟨Y,hY,rfl⟩ := E.onto y
  obtain ⟨Z,hZ,rfl⟩ := E.onto z
  exact (Submodule.mem_dualCoannihilator _).mp hx ((T.T.flip (E.P Y)).flip (E.P Z))
    ⟨_,Submodule.subset_span ⟨Y,hY,Z,hZ,rfl⟩,E.bracket Y hY Z hZ⟩

theorem time_exists {κ : Type*} [Fintype κ] {m : κ → U} (h : Condition T m) :
    ∃ Z ∈ derived e E.N, E.mark Z = ∑ j, (T.T (m j)).flip (m j) := by
  apply E.onto_mark
  refine (Submodule.mem_dualAnnihilator _).mpr fun y hy => ?_
  rw [LinearMap.sum_apply]
  exact h y hy

theorem inside (hZ : Z ∈ derived e E.N) : Z ∈ E.N :=
  derived_le E.C E.inner hZ

end Source

end QINilpotent.PaperI.Traces
