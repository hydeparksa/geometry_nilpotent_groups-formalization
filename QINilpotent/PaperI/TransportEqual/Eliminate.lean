module

public import QINilpotent.PaperI.TransportEqual.System

/-! A derivative estimate on the distinguished flow eliminates each regular row. Exclusion transfers from these rows to the system of second potentials. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Representatives T E}
    {d : U} (h : Definite T d)

open Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {m : α → U} [FiniteDimensional ℝ L] [MeasurableSpace L]
    {ξ : Measure L} {K : E →ₗ[ℝ] Family e μ} {W : Dual ℝ U →ₗ[ℝ] Family e μ}
variable [FiniteDimensional ℝ E]

namespace Equation

variable (q : Equation H v ξ P m K W) (red : Reduced T)
    (mr : ∀ j, m j ∈ radical T) (my : m Y = d)
include q h red my

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ L] in
theorem excludes
    (zero : ∀ l ∈ (radical T).dualAnnihilator, High (Square μ) ξ (W l) → l = 0) :
    Excludes H v ξ K Y := by
  intro x hx
  apply P.read_zero h
  apply zero _ (P.read_regular red (first_le_radical T h.1) x)
  have he := q Y x
  rw [my] at he
  simpa only [sub_sub_cancel] using hx.sub (squareCosts μ) he

variable [BorelSpace L] [IsAddHaarMeasure ξ] [Finite α]
include mr

theorem eliminate {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)
    (der : High (Square μ) ξ (letter H v Y (W l))) :
    High (Square μ) ξ (W l) := by
  obtain ⟨x,rfl⟩ := P.read_covers h hl
  have he := q Y x
  rw [my] at he
  have hh := (q.edges h red mr my).high x ((torsion_congr ξ (squareCosts μ) H he).mpr
    (torsion_of_derivative ξ (squareCosts μ) H der))
  simpa only [sub_sub_cancel] using hh.sub (squareCosts μ) he

theorem commute (zero : ∀ l ∈ (radical T).dualAnnihilator, High (Square μ) ξ (W l) → l = 0)
    (I J : α) (hi : m I ∈ T.first) :
    Commute (P.row h (m I)) (P.row h (m J)) :=
  P.commute h hi (q.edges h red mr my) (q.excludes h red my zero)
    (q.intertwines h red mr my I) (q.intertwines h red mr my J)

end Equation

end QINilpotent.PaperI.Transport
