module

public import QINilpotent.PaperI.OrderedLocal.Injective

/-! At height zero no fresh bound is needed. Commuting a power of an
available letter past the unit letter gives precisely the torsion
required by the monic criterion on a missing regular coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*}
open Traces Scaling Transport
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L}
    {H : Stratified e δ i c} {v : Basis α ℝ V}
    {A : FrameList F α} {u : ι → Family e μ} {b : Axis F → Family e μ}
    {K : Have F → Family e μ} {m : Family e μ}

namespace Local

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]
variable (h : Local H v ν A u b K m)
include h

theorem missing_torsion (j : Miss F) (l : Have F) :
    u j ∈ torsion (squareCosts μ) H ν (i (v (A.p l))) := by
  let X := i (v (A.p l))
  let M : Submodule ℝ (Family e μ) := torsion (squareCosts μ) H ν X
  have t : letter H v (A.x j) m ∈ M :=
    torsion_of_derivative ν (squareCosts μ) H (h.separate j l)
  have a : letter H v A.y (letter H v (A.x j) m) ∈ M :=
    torsion_derivative ν (squareCosts μ) H t _
  have s := torsion_of_high ν (squareCosts μ) H (h.unit j) X
  exact (add_sub_cancel_left _ _ : letter H v A.y (letter H v (A.x j) m) + u j -
    letter H v A.y (letter H v (A.x j) m) = u j) ▸ M.sub_mem s a

variable [Finite α]

theorem missing_high (red : Reduced T) (j : Miss F) : High (Square μ) ν (u j) :=
  h.regular red j (h.missing_torsion j)

theorem available (red : Reduced T) (exclude : ∀ j, ¬ High (Square μ) ν (u j)) :
    ∀ j, Available F j := by
  intro j
  by_contra hj
  exact exclude j (h.missing_high red ⟨j,hj⟩)

end Local

end Ordered

end QINilpotent.PaperI
