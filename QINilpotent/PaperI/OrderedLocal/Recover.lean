module

public import QINilpotent.PaperI.OrderedLocal.Rows
public import QINilpotent.PaperI.OrderedLocal.Exclusion

/-! The measured equations eq:local imply the reduced system used by
the character test. The sign of the missing block comes from moving
the radical argument through the last two slots. -/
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
    {Z : Dual ℝ U →ₗ[ℝ] Family e μ} {A : FrameList F α}
    {K : Have F → Family e μ} {m : Family e μ}

structure LocalRows (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (A : FrameList F α) (Z : Dual ℝ U →ₗ[ℝ] Family e μ)
    (K : Have F → Family e μ) (m : Family e μ) : Prop where
  first : ∀ l a, High (Square μ) ν
    (letter H v a (K l) - Z (slot T (F.e l) (A.mark a)))
  second : ∀ a d, High (Square μ) ν
    (letter H v d (letter H v a m) + Z (slot T (A.mark a) (A.mark d)))

theorem LocalRows.recover (h : LocalRows H v ν A Z K m) (red : Reduced T) :
    Local H v ν A (Z ∘ F.x) (Z ∘ read F) K m := by
  constructor
  · intro l a
    have hh := h.first l a
    simp only [slot_first red,_root_.map_sum,map_smul] at hh
    exact hh
  · intro j k
    have hh := h.second (A.x j) (A.x k)
    rw [A.section_eq,A.section_eq,slot_second,map_sub] at hh
    simp only [_root_.map_sum,map_smul] at hh
    rw [show ∀ x y z : Family e μ, x+(y-z) = x-z+y by intros; abel] at hh
    exact hh
  · intro a ha
    have hh := h.second a a
    rwa [slot_radical red ha ha,map_zero,add_zero] at hh
  · intro j
    have hh := h.second (A.x j) A.y
    rw [A.section_eq,A.unit_eq,slot_unit] at hh
    exact hh
  · intro j l
    have hh := h.second (A.x j) (A.p l)
    have ne : j.val ≠ l.val := fun e => j.property (e.symm ▸ l.property)
    rwa [A.section_eq,A.square_eq,slot_square,ite_eq_right ne,map_zero,add_zero] at hh

end Ordered

end QINilpotent.PaperI
