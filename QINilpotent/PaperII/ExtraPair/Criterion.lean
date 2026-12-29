module

public import QINilpotent.PaperII.ExtraPair.Extend

/-! To recognise the alternating layers it suffices to check only the marked strings, at the prescribed highest vector. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : Chevalley K (A.base o) L}

structure Layers (D : Pair K L) (r : Chevalley K (A.base o) L) (x : L) where
  system : Chevalley K A L
  ordinary : old system o = r
  extra : system.X o = x
  evaluation : Evaluation system
  identified : Identification D evaluation o

theorem Layers.old_generator (t : Layers D r x) (i : Node o) :
    t.evaluation.map (gen K A i.val) = r.X i := by
  rw [t.evaluation.letter]
  exact congrArg (fun s => s.X i) t.ordinary

theorem Layers.new_generator (t : Layers D r x) : t.evaluation.map (gen K A o) = x :=
  (t.evaluation.letter o).trans t.extra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [CharZero K] [FiniteDimensional K L] [IsAlgClosed K]

theorem Highest.layers (h : Highest D r x) (R : Realisation V A o) (a : R.Independent)
    (b : ∀ N : Submodule K L, (∀ u ∈ D.P, ∀ v ∈ D.P, ⁅u,v⁆ ∈ N) → D.k ≤ N)
    (k : ExactRow r x) : Nonempty (Layers D r x) := by
  obtain ⟨y,g⟩ := h.normal (R.positive_base a) k
  have t : (h.extend g).X o = x := insert_self _
  have m : Model D (h.extend g) o :=
    ⟨by rw [t]; exact h.mem,h.marked,by rw [h.extend_old g,h.ordinary],b⟩
  obtain ⟨e⟩ := alternating R a m (h.extend_regular g)
  exact ⟨h.extend g,h.extend_old g,t,_,e⟩

end QINilpotent.PaperII.PeriodicModel
