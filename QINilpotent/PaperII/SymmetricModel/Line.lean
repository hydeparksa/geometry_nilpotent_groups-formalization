module

public import QINilpotent.PaperII.SymmetricModel.Null

/-! The standard highest line in the natural representation. The new column records the labels of its first or second tensor power. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
open Serre PeriodicModel
variable {ι : Type*} [DecidableEq ι] [Fintype I] {o : ι} {A : Datum ι}
    {r : Chevalley K (A.base o) (Matrix I I K)} {s : Signs K I}
    {a b : I → K} {q : K}

structure Line (s : Signs K I) (r : Chevalley K (A.base o) (Matrix I I K))
    (a : I → K) (q : K) : Prop where
  ordinary : r.generated.toSubmodule = s.skews
  regular : ∀ i, r.H i ≠ 0
  marked : ∃ i : Node o, A.bond i.val o ≠ 0
  ne : a ≠ 0
  high : ∀ i, r.Y i *ᵥ a = 0
  weight : ∀ i, r.H i *ᵥ a = -((A.bond i.val o : K)/q) • a

namespace Line
variable (h : Line s r a q)
include h

theorem letter (i : Node o) : r.X i ∈ s.skews := by rw [← h.ordinary]; exact r.X_mem i

theorem opposite (i : Node o) : r.Y i ∈ s.skews := by rw [← h.ordinary]; exact r.Y_mem i

theorem toral (i : Node o) : r.H i ∈ s.skews := by rw [← h.ordinary]; exact r.H_mem i

theorem null [CharZero K] (n : q ≠ 0) : s.form a a = 0 := by
  obtain ⟨i,m⟩ := h.marked
  exact s.null_of_weight (h.toral i) (h.weight i)
    (neg_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr m) n))

end Line

def Row (A : Datum ι) (o : ι) (m : ℕ) := ∀ i : Node o, A.bond i.val o ≠ 0 → A.bond o i.val = m

end QINilpotent.PaperII.OrthogonalModel
