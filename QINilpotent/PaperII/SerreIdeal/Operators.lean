module

public import QINilpotent.PaperII.SerreIdeal.Strata

/-! The ordinary simple operators act on the ideal and preserve its ordinary grading. -/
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

omit [Fintype ι] in
theorem up_block (P : ℤ → Prop) (i : Node o) (h : u ∈ block K A (fun d => P (d o))) :
    ⁅gen K A i.val,u⁆ ∈ block K A (fun d => P (d o)) := by
  refine block_induction (fun z => ⁅gen K A i.val,z⁆ ∈ block K A (fun d => P (d o))) h
    ?_ (by rw [lie_zero]; exact Submodule.zero_mem _) ?_
  · intro d n x k
    exact mem_block (d := d + unit i.val) (by simpa [Ne.symm i.property] using n)
      (raise_mem _ k)
  · intro x y a b
    rw [lie_add]; exact Submodule.add_mem _ a b

theorem down_block (P : ℤ → Prop) (i : Node o) (h : u ∈ block K A (fun d => P (d o))) :
    (lowering K A i.val).value u ∈ block K A (fun d => P (d o)) := by
  let S := block K A (fun d => P (d o))
  refine block_le (N := S.comap (lowering K A i.val).value)
    (fun d n x k => ?_) h
  exact mem_block (p := fun d => P (d o)) (d := d - unit i.val)
    (by simpa [Ne.symm i.property] using n) (lower_mem _ k)

theorem axis_block (i : ι) (h : u ∈ block K A p) : axis K A i u ∈ block K A p := by
  refine block_le (N := (block K A p).comap (axis K A i).toLinearMap)
    (fun d n x k => ?_) h
  change axis K A i x ∈ block K A p
  rw [marked i k]
  exact Submodule.smul_mem _ _ (mem_block n k)

variable (K) (A : Datum ι) (i : Node o)

noncomputable def up : End K (upper K A o) :=
  (ad K _ (gen K A i.val)).restrict (p := above K A o) (q := above K A o)
    (fun _ m => above_lie (gen K A i.val) m)

noncomputable def down : End K (upper K A o) :=
  (lowering K A i.val).value.restrict (p := above K A o) (q := above K A o)
    (fun _ m => down_block (0 < ·) i m)

noncomputable def diagonal : End K (upper K A o) :=
  (axis K A i.val).toLinearMap.restrict (p := above K A o) (q := above K A o)
    (fun _ m => axis_block i.val m)

end QINilpotent.PaperII.Serre
