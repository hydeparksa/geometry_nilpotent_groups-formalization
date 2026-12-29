module

public import QINilpotent.PaperII.ImageWords.Data

/-! The span of the paired lowering words is stable under every neutral operator and raising. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {r : Rules ι} {a : Peak r V} {b : Peak r W} {v u : V} {w z : W}
namespace Linked

theorem sub (x : Linked a b v w) (y : Linked a b u z) : Linked a b (v-u) (w-z) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using x.add (y.scale (-1))

theorem middle (h : Linked a b v w) (i j : ι) :
    Linked a b (neutral a.F a.E i j v) (neutral b.F b.E i j w) := by
  induction h with
  | start => rw [a.marked,b.marked]; exact .scale _ .start
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ h k => rw [map_add,map_add]; exact h.add k
  | scale t _ h => rw [map_smul,map_smul]; exact h.scale t
  | step k h ih =>
    rw [a.move,b.move]
    exact (ih.step k).add ((h.step _).scale _)

theorem raise (h : Linked a b v w) (i : ι) : Linked a b (a.E i v) (b.E i w) := by
  induction h with
  | start => rw [a.killed,b.killed]; exact .zero
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ h k => rw [map_add,map_add]; exact h.add k
  | scale t _ h => rw [map_smul,map_smul]; exact h.scale t
  | step j h ih =>
    simpa only [neutral_apply,sub_add_cancel] using (h.middle i j).add (ih.step j)

theorem total (s : a.Spans) (b : Peak r W) (v : V) : ∃ w, Linked a b v w := by
  let P : Submodule ℝ V :=
    { carrier := {u | ∃ w, Linked a b u w}
      zero_mem' := ⟨0,.zero⟩
      add_mem' := by rintro _ _ ⟨w,h⟩ ⟨z,k⟩; exact ⟨_,h.add k⟩
      smul_mem' := by rintro t _ ⟨w,h⟩; exact ⟨_,h.scale t⟩ }
  exact s P ⟨_,.start⟩ (fun i _ ⟨w,h⟩ => ⟨_,h.step i⟩) v

end Linked

end QINilpotent.PaperII.Images
