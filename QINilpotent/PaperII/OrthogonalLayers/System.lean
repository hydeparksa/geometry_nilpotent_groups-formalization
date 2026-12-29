module

public import QINilpotent.PaperII.OrthogonalLayers.Length

/-! The ordinary simple system is taken inside the orthogonal Lie algebra. The generation and the non-empty marking used by the matrix criteria now follow. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped RealInnerProductSpace

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Datum ι} {o : ι} {i j : Node o} {q m : ℕ} {e : V} {α : Node o → V}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K I : Type*} [Field K] [DecidableEq I] [Fintype I] {s : Signs K I}
    {a : I → K}
open Matrix

def Signs.algebra (s : Signs K I) : LieSubalgebra K (Matrix I I K) :=
  ⟨s.skews,fun h g => s.kk h g⟩

variable {r : Chevalley K (A.base o) s.algebra}

def matrices (r : Chevalley K (A.base o) s.algebra) := r.map s.algebra.incl

structure Standard (r : Chevalley K (A.base o) s.algebra) (a : I → K) (q : ℕ)
    [Fintype ι] : Prop where
  basis : r.IsBasis
  ne : a ≠ 0
  high : ∀ i, (r.Y i).val *ᵥ a = 0
  weight : ∀ i, (r.H i).val *ᵥ a = -((A.bond i.val o : K)/(q:K)) • a

namespace Standard
variable [Fintype ι] [CharZero K] (h : Standard r a q)
include h

theorem generated (p : PositiveDatum (A.base o)) :
    (matrices r).generated.toSubmodule = s.skews := by
  have t : (matrices r).generated = r.generated.map s.algebra.incl := by
    rw [Chevalley.generated,Chevalley.generated,LieSubalgebra.map_lieSpan,
      Set.image_union,← Set.range_comp,← Set.range_comp]
    rfl
  rw [t,h.basis.generates p,← LieSubalgebra.map_top,LieSubalgebra.incl_range]
  rfl

theorem line (c : Coordinates A o α e q) (hm : q*m = 2) (l : Row A o m) :
    Line s (matrices r) a (q:K) where
  ordinary := h.generated ((c.model hm l).positive_base (c.model_independent hm l))
  regular i z := h.basis.regular i (Subtype.ext z)
  marked := c.marked (Nat.pos_of_ne_zero (fun t => by simp [t] at hm))
  ne := h.ne
  high := h.high
  weight := h.weight

end Standard

end QINilpotent.PaperII.OrthogonalModel
