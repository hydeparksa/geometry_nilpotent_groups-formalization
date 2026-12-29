module

public import QINilpotent.PaperI.TraceAdapt.Rows

/-! Use the prescribed markings on the chosen subspace and the original frame for its complement. Only the latter costs a regular power. -/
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

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

open Transport
namespace Plan
variable (A : Plan E B κ) [Fintype ι]

noncomputable def coordinates : Coordinates T (κ ⊕ ι) where
  e := Sum.elim A.m f.e
  r := Sum.elim A.adapted_rows.choose (fun i => (f.e.coord i).comp (outside B))
  rest x := by
    have hx : outside B (dismissed f x) = 0 :=
      outside_kill (A.le (first_le_radical T (T.common_le_first (dismissed_mem f x))))
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,A.adapted_rows.choose_spec.2,LinearMap.comp_apply,
      Basis.coord_apply,f.e.sum_repr]
    change x - ((x - dismissed f x - outside B (x - dismissed f x)) + outside B x) ∈ T.common
    rw [map_sub,hx,sub_zero,sub_add_cancel,sub_sub_cancel]
    exact dismissed_mem f x

theorem coord_common (j : κ) :
    A.coordinates.r (.inl j) ∈ T.common.dualAnnihilator :=
  A.adapted_rows.choose_spec.1 j

theorem coord_regular (i : ι) :
    A.coordinates.r (.inr i) ∈ (radical T).dualAnnihilator :=
  off_regular A.le _

end Plan

end QINilpotent.PaperI.Traces
