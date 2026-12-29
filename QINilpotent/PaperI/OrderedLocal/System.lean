module

public import QINilpotent.PaperI.OrderedFrame.Decomposition
public import QINilpotent.PaperI.OrderedSymbol.Eliminate

/-! Paper I §13, eq:local. We retain only the ordered Hessian entries
and the pure radical squares used by the symbol argument. The markings
of different letters may coincide. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*}
open Traces Scaling

structure FrameList (F : Transport.Frame T ι) (α : Type*) where
  mark : α → U
  x : Miss F → α
  p : Have F → α
  y : α
  section_eq : ∀ j, mark (x j) = F.e j
  square_eq : ∀ h, mark (p h) = square F h
  unit_eq : mark y = F.d
  cover : ∀ a, mark a ∈ radical T ∨ ∃ j, a = x j

theorem FrameList.y_mem (A : FrameList F α) : A.mark A.y ∈ radical T := by
  rw [A.unit_eq]
  exact first_le_radical T F.passive

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L}
    {H : Stratified e δ i c} {v : Basis α ℝ V}

structure Local (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L) (A : FrameList F α)
    (u : ι → Family e μ) (b : Axis F → Family e μ)
    (K : Have F → Family e μ) (m : Family e μ) : Prop where
  first : ∀ h a, High (Square μ) ν (letter H v a (K h) -
    ∑ j, T.T (F.e h) (F.e j) (A.mark a) • u j)
  second : ∀ j k : Miss F, High (Square μ) ν
    (letter H v (A.x k) (letter H v (A.x j) m) - (∑ l, entry F j k l • b l) +
      ∑ l, T.T (F.e j) (F.e l) (F.e k) • u l)
  square : ∀ a, A.mark a ∈ radical T → High (Square μ) ν
    (letter H v a (letter H v a m))
  unit : ∀ j : Miss F, High (Square μ) ν (letter H v A.y (letter H v (A.x j) m) + u j)
  separate : ∀ j h, High (Square μ) ν (letter H v (A.p h) (letter H v (A.x j) m))

variable {A : FrameList F α} {u : ι → Family e μ} {b : Axis F → Family e μ}
    {K : Have F → Family e μ} {m : Family e μ}

theorem Local.projection (h : Local H v ν A u b K m) (l : Have F) :
    High (Square μ) ν (letter H v (A.p l) (K l) - u l) := by
  have t := h.first l (A.p l)
  rw [A.square_eq] at t
  simpa [square_entry F l.property,ite_smul] using t

end Ordered

end QINilpotent.PaperI
