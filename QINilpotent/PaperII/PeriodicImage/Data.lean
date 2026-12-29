module

public import QINilpotent.PaperII.PeriodicModel.Extend

/-! The simple matrices of degree zero generate the even algebra. The extra letter is a non-trivial weight vector of the odd part. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}

def old (s : Chevalley K A L) (o : ι) : Chevalley K (A.base o) L where
  X i := s.X i.val
  Y i := s.Y i.val
  H i := s.H i.val
  hh i j := s.hh _ _
  hx i j := by rw [entry_base,s.hx]
  hy i j := by rw [entry_base,s.hy]
  xy i j := by rw [s.xy]; simp only [Subtype.ext_iff]

structure Model (D : Pair K L) (s : Chevalley K A L) (o : ι) : Prop where
  extra : s.X o ∈ D.P
  marked : ∃ i : Node o, A.bond i.val o ≠ 0
  ordinary : (old s o).generated.toSubmodule = D.k
  brackets : ∀ N : Submodule K L, (∀ x ∈ D.P, ∀ y ∈ D.P, ⁅x,y⁆ ∈ N) → D.k ≤ N

namespace Model
variable (h : Model D s o)
include h

theorem letter (i : Node o) : s.X i.val ∈ D.k := by
  rw [← h.ordinary]
  exact (old s o).X_mem i

theorem opposite (i : Node o) : s.Y i.val ∈ D.k := by
  rw [← h.ordinary]
  exact (old s o).Y_mem i

theorem toral (i : Node o) : s.H i.val ∈ D.k := by
  rw [← h.ordinary]
  exact (old s o).H_mem i

theorem induction (P : L → Prop)
    (X : ∀ i : Node o, P (s.X i.val)) (Y : ∀ i : Node o, P (s.Y i.val))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (scalar : ∀ t : K, ∀ x, P x → P (t • x))
    (bracket : ∀ x y, x ∈ D.k → y ∈ D.k → P x → P y → P ⁅x,y⁆)
    (m : x ∈ D.k) : P x := by
  rw [← h.ordinary] at m
  rw [← h.ordinary] at bracket
  refine LieSubalgebra.lieSpan_induction K (p := fun v _ => P v)
    ?_ zero (fun a b _ _ => add a b) (fun t x _ => scalar t x) bracket m
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact X i
  exact Y i

end Model

end QINilpotent.PaperII.PeriodicModel
