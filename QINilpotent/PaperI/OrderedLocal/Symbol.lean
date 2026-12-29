module

public import QINilpotent.PaperI.OrderedLocal.System

/-! Read each homogeneous equation at a complex character. In
particular the projections onto available lines are forced by the
distinguished frequencies. -/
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

abbrev Index (F : Transport.Frame T ι) := (ι ⊕ Axis F) ⊕ (Have F ⊕ Unit)

def reg (F : Transport.Frame T ι) (j : ι) : Index F := .inl (.inl j)
def mat (F : Transport.Frame T ι) (j : Axis F) : Index F := .inl (.inr j)
def pot (F : Transport.Frame T ι) (j : Have F) : Index F := .inr (.inl j)
def top (F : Transport.Frame T ι) : Index F := .inr (.inr ())

def grade (F : Transport.Frame T ι) : Index F → ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) (fun _ => 0))

def fields (F : Transport.Frame T ι) (u : ι → Family e μ)
    (b : Axis F → Family e μ) (K : Have F → Family e μ) (m : Family e μ) :
    Index F → Family e μ :=
  Sum.elim (Sum.elim u b) (Sum.elim K (fun _ => m))

variable {χ : α → ℂ} {z : Index F → ℂ}
    (h : Local H v ν A u b K m)
    (pair : Matches H v ν (grade F) (fields F u b K m) χ z)

include h pair

theorem sym_first (l : Have F) (a : α) :
    χ a * z (pot F l) = ∑ j, T.T (F.e l) (F.e j) (A.mark a) • z (reg F j) := by
  apply sub_eq_zero.mp
  exact pair ((Pair.first a (pot F l) rfl).sub
    (Pair.combination (reg F) (fun _ => rfl) _)) (h.first l a)

theorem sym_projection (l : Have F) : χ (A.p l) * z (pot F l) = z (reg F l) := by
  apply sub_eq_zero.mp
  exact pair ((Pair.first (A.p l) (pot F l) rfl).sub (Pair.scalar (reg F l) rfl))
    (h.projection l)

theorem sym_second (j k : Miss F) :
    χ (A.x k) * χ (A.x j) * z (top F) - (∑ l, entry F j k l • z (mat F l)) +
      ∑ l, T.T (F.e j) (F.e l) (F.e k) • z (reg F l) = 0 := by
  exact pair (((Pair.second (A.x j) (A.x k) (top F) rfl).sub
    (Pair.combination (mat F) (fun _ => rfl) _)).add
    (Pair.combination (reg F) (fun _ => rfl) _)) (h.second j k)

theorem sym_radical (a : α) (ha : A.mark a ∈ radical T) : χ a * z (top F) = 0 := by
  have hh : χ a * χ a * z (top F) = 0 :=
    pair (Pair.second a a (top F) rfl) (h.square a ha)
  rw [mul_assoc] at hh
  rcases mul_eq_zero.mp hh with t | t
  · rw [t,zero_mul]
  exact t

theorem sym_missing (j : Miss F) : z (reg F j) = 0 := by
  have e : χ A.y * χ (A.x j) * z (top F) + z (reg F j) = 0 :=
    pair ((Pair.second (A.x j) A.y (top F) rfl).add
      (Pair.scalar (reg F j) rfl)) (h.unit j)
  rwa [mul_comm (χ A.y),mul_assoc,sym_radical h pair _ A.y_mem,mul_zero,zero_add] at e

end Local

end Ordered

end QINilpotent.PaperI
