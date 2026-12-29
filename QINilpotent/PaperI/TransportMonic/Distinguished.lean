module

public import QINilpotent.PaperI.TransportMonic.System

/-! Two uses of monicity. A pure power in the distinguished direction suffices, and each other letter supplies its own scalar relation. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Estimates

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : E →ₗ[ℝ] Family e μ} [Finite α]

theorem Edges.high (h : Edges H v ν K Y) (X : E)
    (p : letter H v Y (K X) ∈ torsion (squareCosts μ) H ν (i (v Y))) :
    High (Square μ) ν (letter H v Y (K X)) := by
  let b := Module.finBasis ℝ E
  obtain ⟨r,hr,er,_⟩ := letter_pair H v K b Y X 0 0
  have g : Graded (fun _ => 1) (fun _ => 1) (system H v ν K b) := fun _ h => ⟨_,h.1⟩
  apply monic_real H (squareCosts μ) v (fun _ => one_pos) g (h.restricted b) hr
    (f := fun k => ofReal (K (b k))) (fun _ h => h.2) er
  rintro j (rfl : j = Y)
  exact p

theorem Edges.relation (h : Edges H v ν K Y) (X : E) (j : α) :
    ∃ (m : ℕ) (r : Row α Unit), Monic (fun _ => 1) {Y} j m r ∧
      evaluate (operators μ H v) (fun _ => ofReal (letter H v Y (K X))) r ∈
        complexHigh e μ ν (squareCosts μ) := by
  let b := Module.finBasis ℝ E
  obtain ⟨r,hr,er,_⟩ := letter_pair H v K b Y X 0 0
  have g : Graded (fun _ => 1) (fun _ => 1) (system H v ν K b) := fun _ h => ⟨_,h.1⟩
  rw [← er]
  exact monic_transfer (fun _ => one_pos) g (h.restricted b) hr
    (operators_step H μ v (n := c) (by omega)) (high_stable H (squareCosts μ) v)
    (fun _ h => h.2) j

end QINilpotent.PaperI.Transport
