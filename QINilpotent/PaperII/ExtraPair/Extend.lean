module

public import QINilpotent.PaperII.ExtraPair.Normal

/-! Adjoining the normalised pair gives the full simple commutators, including at the extra node. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : Chevalley K (A.base o) L}

def insertAt (o : ι) (x : L) (v : Node o → L) (i : ι) := if h : i = o then x else v ⟨i,h⟩

omit [LieRing L] in
@[simp] theorem insert_self (v : Node o → L) : insertAt o x v o = x := dite_eq_left rfl

omit [LieRing L] in
@[simp] theorem insert_old (v : Node o → L) (i : Node o) :
    insertAt o x v i.val = v i := dite_eq_right i.property

theorem node_cases (o i : ι) : o = i ∨ ∃ j : Node o, i = j.val := by
  by_cases a : i = o
  · exact .inl a.symm
  exact .inr ⟨⟨i,a⟩,rfl⟩

namespace Highest
variable (h : Highest D r x) (g : Normal r x y)

def extend : Chevalley K A L where
  X := insertAt o x r.X
  Y := insertAt o y r.Y
  H := insertAt o ⁅x,y⁆ r.H
  hh := by
    have q (i : Node o) : ⁅r.H i,⁅x,y⁆⁆ = 0 := by
      rw [leibniz_lie,h.weight,g.weight,smul_lie,lie_smul,neg_smul,neg_add_cancel]
    intro i j
    rcases node_cases o i with rfl|⟨i,rfl⟩ <;> rcases node_cases o j with rfl|⟨j,rfl⟩ <;>
      simp only [insert_old,insert_self,lie_self,q,r.hh]
    rw [← lie_skew,q,neg_zero]
  hx := by
    intro i j
    rcases node_cases o i with rfl|⟨i,rfl⟩ <;> rcases node_cases o j with rfl|⟨j,rfl⟩ <;>
      simp only [insert_old,insert_self]
    · rw [g.first,Datum.entry,ite_eq_left rfl]; norm_num
    · simpa only [Datum.entry,ite_eq_right (Ne.symm j.property),Int.cast_neg,
        Int.cast_natCast,neg_smul,neg_neg] using g.rowX j
    · simpa only [Datum.entry,ite_eq_right i.property,Int.cast_neg,
        Int.cast_natCast,neg_smul,neg_neg] using h.weight i
    simpa only [entry_base] using r.hx i j
  hy := by
    intro i j
    rcases node_cases o i with rfl|⟨i,rfl⟩ <;> rcases node_cases o j with rfl|⟨j,rfl⟩ <;>
      simp only [insert_old,insert_self]
    · rw [g.second,Datum.entry,ite_eq_left rfl]; norm_num
    · simpa only [Datum.entry,ite_eq_right (Ne.symm j.property),Int.cast_neg,
        Int.cast_natCast,neg_smul,neg_neg] using g.rowY j
    · simpa only [Datum.entry,ite_eq_right i.property,Int.cast_neg,
        Int.cast_natCast,neg_smul,neg_neg] using g.weight i
    simpa only [entry_base] using r.hy i j
  xy := by
    intro i j
    rcases node_cases o i with rfl|⟨i,rfl⟩ <;> rcases node_cases o j with rfl|⟨j,rfl⟩ <;>
      simp only [insert_old,insert_self]
    · simp
    · rw [← lie_skew,h.high,neg_zero,ite_eq_right (Ne.symm j.property)]
    · rw [g.low,ite_eq_right i.property]
    rw [r.xy]; simp only [Subtype.ext_iff]

end Highest

namespace Highest
variable (h : Highest D r x) (g : Normal r x y)
include h g

theorem extend_old : old (h.extend g) o = r := by
  unfold old extend
  simp only [insert_old]

theorem extend_regular [CharZero K] (i : ι) : (h.extend g).H i ≠ 0 := by
  rcases node_cases o i with rfl|⟨j,rfl⟩
  · intro e
    change insertAt o ⁅x,y⁆ r.H o = 0 at e
    rw [insert_self] at e
    have q := g.first
    rw [e,zero_lie] at q
    exact smul_ne_zero two_ne_zero h.ne q.symm
  change insertAt o ⁅x,y⁆ r.H j.val ≠ 0
  rw [insert_old]
  exact h.regular j

end Highest

end QINilpotent.PaperII.PeriodicModel
