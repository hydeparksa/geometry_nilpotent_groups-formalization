module

public import QINilpotent.PaperI.TraceHeat.Theorem

/-! All subsequent estimates refer to the same spanning family, the same time direction and the same weights. -/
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

structure Plan (E : Source e S f) (B : Submodule ℝ U) (κ : Type) [Fintype κ] where
  le : radical T ≤ B
  x : κ → L
  inside : ∀ j, x j ∈ E.N ⊓ B.comap E.P
  span : E.N ⊓ B.comap E.P ≤ Submodule.span ℝ (range x)
  Z : L
  derived : Z ∈ derived e E.N
  trace : E.mark Z = ∑ j, (T.T (E.P (x j))).flip (E.P (x j))

namespace Plan
variable (A : Plan E B κ)

noncomputable def list : Option κ → L
  | none => A.Z
  | some j => A.x j

noncomputable def m (j : κ) := E.P (A.x j)

theorem marked (j : κ) : A.m j ∈ B := (A.inside j).2

theorem marks_span : B ≤ Submodule.span ℝ (range A.m) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := E.onto x
  have he : range A.m = E.P '' range A.x := (range_comp _ _)
  rw [he,← Submodule.map_span]
  exact ⟨_,A.span ⟨hy,hx⟩,rfl⟩

theorem in_list (j : Option κ) : A.list j ∈ E.N := by
  cases j with
  | none => exact E.inside A.derived
  | some j => exact (A.inside j).1

theorem over_list (j : Option κ) : A.list j ∈ E.N ⊓ B.comap E.P := by
  cases j with
  | none =>
    refine ⟨E.inside A.derived,?_⟩
    change E.P A.Z ∈ B
    rw [E.zero _ A.derived]
    exact B.zero_mem
  | some j => exact A.inside j

theorem admissible (j : Option κ) : E.admissible (A.list j) (weights j) := by
  refine ⟨A.in_list _,?_⟩
  cases j
  · exact Or.inr ⟨le_rfl,A.derived⟩
  exact Or.inl le_rfl

end Plan

end QINilpotent.PaperI.Traces
