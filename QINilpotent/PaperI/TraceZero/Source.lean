module

public import QINilpotent.PaperI.TraceZero.Result

/-! Finite spanning lists of arbitrary universe are reindexed by a finite ordinal before adjoining the time letter. The trace condition is unchanged. -/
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

variable {B : Submodule ℝ U} {E : Source e S f}
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}
universe w
variable (FR : Heat.Input.{0,w}) (zero : ∀ g, E.k 0 g 2 = 0)

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

include FR zero

theorem Source.result {κ : Type*} [Fintype κ] (le : radical T ≤ B) (X : κ → L)
    (span : Submodule.span ℝ (range X) = E.N ⊓ B.comap E.P)
    (cond : Condition T (E.P ∘ X)) : Result T B S (E.J B) E.u (costs E.u) := by
  let a := (Fintype.equivFin κ).symm
  let x := X ∘ a
  have hx : Submodule.span ℝ (range x) = E.N ⊓ B.comap E.P := by
    rw [show range x = range X from a.surjective.range_comp X,span]
  have hc : Condition T (E.P ∘ x) := fun y hy =>
    (Fintype.sum_equiv a _ _ (fun _ => rfl)).trans (cond y hy)
  obtain ⟨Z,hZ,hz⟩ := E.time_exists hc
  let A : Plan E B (Fin (Fintype.card κ)) :=
    ⟨le,x,fun j => by rw [← hx]; exact Submodule.subset_span (mem_range_self j),hx.ge,Z,hZ,hz⟩
  exact A.result FR zero

end QINilpotent.PaperI.Traces
