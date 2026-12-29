module

public import QINilpotent.PaperII.SerreEvaluation.Central

/-! The ordinary grading of the presentation. Integrality makes it convenient to index the layers by all integers. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}

theorem slice_layer (h : u ∈ slice K A d) (e : d o = a) : u ∈ layer K A o a :=
  mem_block e h

theorem layer_gen (K : Type*) [Field K] (A : Datum ι) (o i : ι) :
    gen K A i ∈ layer K A o (unit i o) := layer_mem (letter_mem K (gen K A) i)

theorem layer_extra (K : Type*) [Field K] (A : Datum ι) (o : ι) :
    gen K A o ∈ layer K A o 1 :=
  slice_layer (letter_mem K (gen K A) o) (by simp)

theorem layer_old (K : Type*) [Field K] (A : Datum ι) (i : Node o) :
    gen K A i.val ∈ layer K A o 0 :=
  slice_layer (letter_mem K (gen K A) i.val) (by simp [Ne.symm i.property])

theorem layer_lie (h : u ∈ layer K A o a) (k : v ∈ layer K A o b) :
    ⁅u,v⁆ ∈ layer K A o (a+b) := by
  refine block_induction (fun z => ⁅z,v⁆ ∈ layer K A o (a+b)) h ?_
    (by rw [zero_lie]; exact Submodule.zero_mem _)
    (fun x y hx hy => by rw [add_lie]; exact Submodule.add_mem _ hx hy)
  intro d t x hx
  refine block_induction (fun z => ⁅x,z⁆ ∈ layer K A o (a+b)) k ?_
    (by rw [lie_zero]; exact Submodule.zero_mem _)
    (fun y z hy hz => by rw [lie_add]; exact Submodule.add_mem _ hy hz)
  intro e m y hy
  exact slice_layer (piece_lie hx hy) (congrArg₂ (· + ·) t m)

theorem layer_step (i : Node o) (h : u ∈ layer K A o a) :
    ⁅gen K A i.val,u⁆ ∈ layer K A o a := up_block (· = a) i h

end QINilpotent.PaperII.Serre
