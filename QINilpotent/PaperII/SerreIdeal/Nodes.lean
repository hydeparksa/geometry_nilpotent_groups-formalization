module

public import QINilpotent.PaperII.Chevalley.Local

/-! Delete the distinguished node. An integral degree on the old nodes extends by zero at the new one. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}
variable [Fintype ι]

abbrev Node (o : ι) := {i : ι // i ≠ o}

def Datum.base (A : Datum ι) (o : ι) : Datum (Node o) where
  bond i j := A.bond i.val j.val
  zero i j := A.zero i.val j.val

omit [Fintype ι] in
theorem entry_base (A : Datum ι) (i j : Node o) :
    (A.base o).entry i j = A.entry i.val j.val := by
  simp [Datum.entry,Datum.base,Subtype.ext_iff]

def insertZero (d : Node o → ℤ) (i : ι) := if h : i = o then 0 else d ⟨i,h⟩

omit [Fintype ι] in
@[simp] theorem insert_self (d : Node o → ℤ) : insertZero d o = 0 := by
  simp [insertZero]

omit [Fintype ι] in
@[simp] theorem insert_node (d : Node o → ℤ) (i : Node o) : insertZero d i.val = d i := by
  simp [insertZero,i.property]

theorem sum_nodes {E : Type*} [AddCommMonoid E] (f : ι → E) (h : f o = 0) :
    ∑ i : Node o, f i.val = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ o) f]
  conv_rhs =>
    arg 2
    rw [Finset.sum_eq_zero (fun i _ => (congrArg f (not_not.mp i.property)).trans h)]
  rw [add_zero]

theorem mark_base (A : Datum ι) (i : Node o) (d : Node o → ℤ) :
    mark A i.val (insertZero d) = mark (A.base o) i d := by
  rw [mark,← sum_nodes (o := o) _ (by simp)]
  simp [mark,entry_base]

end QINilpotent.PaperII.Serre
