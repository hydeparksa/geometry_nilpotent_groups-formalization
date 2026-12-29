module

public import QINilpotent.PaperII.SerreIdeal.FiniteType

/-! The positive-degree ideal and the support of the scalar part of each ordinary lowering. -/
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

noncomputable abbrev above (K : Type*) [Field K] (A : Datum ι) (o : ι) :=
  block K A (fun d => 0 < d o)

theorem above_lie (u : Positive K A) (h : v ∈ above K A o) : ⁅u,v⁆ ∈ above K A o := by
  refine by_degree (fun z => ⁅z,v⁆ ∈ above K A o) ?_ ?_ ?_ u
  · intro d x m
    by_cases b : slice K A d = ⊥
    · rw [b,Submodule.mem_bot] at m
      rw [m,zero_lie]; exact Submodule.zero_mem _
    refine block_induction (fun z => ⁅x,z⁆ ∈ above K A o) h ?_ ?_ ?_
    · intro e n y k
      exact mem_block (d := d+e) (add_pos_of_nonneg_of_pos (piece_nonneg b o) n) (piece_lie m k)
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro x y a b
      rw [lie_add]; exact Submodule.add_mem _ a b
  · rw [zero_lie]; exact Submodule.zero_mem _
  · intro x y a b
    rw [add_lie]; exact Submodule.add_mem _ a b

noncomputable def upper (K : Type*) [Field K] (A : Datum ι) (o : ι) :
    LieIdeal K (Positive K A) where
  toSubmodule := above K A o
  lie_mem := fun {x _} h => above_lie x h

theorem upper_iff : u ∈ upper K A o ↔ u ∈ above K A o := Iff.rfl

theorem top_letter (K : Type*) [Field K] (A : Datum ι) (o : ι) : gen K A o ∈ upper K A o :=
  mem_block (p := fun d => 0 < d o) (d := unit o) (by simp) (letter_mem K (gen K A) o)

theorem layer_le (h : 0 < a) : layer K A o a ≤ above K A o :=
  block_mono (fun _ t => t.symm ▸ h)

theorem coeff_upper (i : Node o) (h : u ∈ upper K A o) :
    (lowering K A i.val).coeff u = 0 := by
  refine block_induction (fun z => (lowering K A i.val).coeff z = 0)
    (upper_iff.mp h) ?_ (map_zero _) ?_
  · intro d n x k
    apply coeff_zero k
    intro e
    simp [e,Ne.symm i.property] at n
  · intro x y a b
    rw [map_add,a,b,add_zero]

end QINilpotent.PaperII.Serre
