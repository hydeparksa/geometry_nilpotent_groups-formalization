module

public import QINilpotent.PaperII.Chevalley.Weights

/-! Bracketing with a generator of the opposite sign lowers the multidegree, reaching the torus at degree zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι]

theorem torus_piece (h : x ∈ s.torus) (k : y ∈ piece K s.X e) :
    ⁅x,y⁆ ∈ piece K s.X e := by
  refine Submodule.span_induction (p := fun z _ => ⁅z,y⁆ ∈ piece K s.X e) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    rw [s.weight i k]
    exact Submodule.smul_mem _ _ k
  · rw [zero_lie]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [add_lie]; exact Submodule.add_mem _ ha hb
  · intro t a _ ha
    rw [smul_lie]; exact Submodule.smul_mem _ t ha

theorem half_piece (h : x ∈ s.half d) (k : y ∈ piece K s.X e) :
    ⁅x,y⁆ ∈ piece K s.X (d+e) := by
  unfold half at h
  split at h
  · subst d
    rw [zero_add]
    exact s.torus_piece h k
  exact piece_lie h k

theorem piece_half (h : x ∈ piece K s.X d) (k : y ∈ s.half e) :
    ⁅x,y⁆ ∈ piece K s.X (d+e) := by
  rw [← lie_skew,add_comm]
  exact Submodule.neg_mem _ (s.half_piece k h)

theorem opposite_word (i : ι) (h : Word s.X d x) :
    ⁅s.Y i,x⁆ ∈ s.half (d - unit i) := by
  induction h with
  | letter j =>
    rw [s.yx]
    split
    · subst j
      rw [sub_self,s.half_zero]
      exact s.torus.neg_mem (s.H_mem_torus i)
    exact Submodule.zero_mem _
  | @bracket d e x y hx hy a b =>
    rw [leibniz_lie]
    apply s.piece_le_half
    apply Submodule.add_mem
    · rw [add_sub_right_comm]
      exact s.half_piece a (hy.mem K)
    · rw [add_sub_assoc]
      exact s.piece_half (hx.mem K) b

theorem opposite (i : ι) (h : x ∈ piece K s.X d) :
    ⁅s.Y i,x⁆ ∈ s.half (d - unit i) :=
  piece_le (N := (s.half (d - unit i)).comap (ad K L (s.Y i)))
    (fun _ m => s.opposite_word i m) h

end Chevalley

end QINilpotent.PaperII.Serre
