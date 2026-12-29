module

public import QINilpotent.PaperI.AreaPlane.Single

/-! Continuity in every finite moment on the pair, and commutation of the two translations after sampling. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {π : G →* A} {Y Z : M}

variable {σ : DyadicLaw G} {a s : ℝ} (l : Letters σ e
    (fun j => i (v j)) (fun j => cond j (2*s) a))
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]
    {T : Action A (Hilbert μ)} {f : A → Hilbert μ} {α : M → Hilbert μ}
    {m : ℕ} (C : CentralFiltration d m) (mJ : d.matches J N)
    (P : Spatial T) (hs : T.Strong) (h : PhysicalRow d T J N f α)

omit [IsTopologicalGroup A] [FiniteDimensional ℝ M] in
include H l mJ P hs h in
theorem PhysicalRow.list_regular (hπ : Continuous π) {X : Bool → M}
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • X j))
    (inside : ∀ j, X j ∈ N) (n : ℕ) :
    Regular (sample σ (f ∘ π) n) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have into := Powers.hom_in H v phys mJ inside
  have old := initial_cost H v l (pullSpatial P π) (pullStrong hs hπ) (h.additive into)
    (fun j => h.along into (inside j) (phys j)) (fun j => h.moments _ (inside j))
    (u := max a (2*s)) (fun j => by cases j; exact le_max_left _ _; exact le_max_right _ _)
  exact old.regular (sample_cont σ (h.cont hπ into)) n

variable (hπ : Continuous π)
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • cond j Z Y))

include phys l in
omit [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] [FiniteDimensional ℝ L]
    [IsTopologicalGroup G] in
theorem scaled_order (law : smoothLaw d) (comm : d.ad Y Z = 0)
    (n : ℕ) (g : G) (t u : ℝ) :
    π (σ.act n (g * e.exp (u • i (v true)) * e.exp (t • i (v false)))) =
      π (σ.act n (g * e.exp (t • i (v false)) * e.exp (u • i (v true)))) := by
  simp only [map_mul,l.exp,phys,Bool.cond_true,Bool.cond_false,mul_assoc]
  rw [(axis_commute law comm _ _).eq]

end QINilpotent.PaperI.Areas
