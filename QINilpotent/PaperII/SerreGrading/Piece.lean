module

public import QINilpotent.PaperII.SerreGrading.Words

/-! The bracket respects the multigrading. A component with a non-zero vector contains a non-zero word. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    [DecidableEq ι] {d e f : ι → ℤ} {v : ι → L}

def piece (K : Type*) [Field K] [LieAlgebra K L] (v : ι → L) (d : ι → ℤ) :=
  Submodule.span K {x | Word v d x}

theorem Word.mem (K : Type*) [Field K] [LieAlgebra K L] (h : Word v d x) :
    x ∈ piece K v d := Submodule.subset_span h

theorem letter_mem (K : Type*) [Field K] [LieAlgebra K L] (v : ι → L) (i : ι) :
    v i ∈ piece K v (unit i) := (Word.letter _).mem K

theorem piece_le {N : Submodule K L} (h : ∀ x, Word v d x → x ∈ N) : piece K v d ≤ N :=
  Submodule.span_le.mpr h

theorem piece_lie (hx : x ∈ piece K v d) (hy : y ∈ piece K v e) :
    ⁅x,y⁆ ∈ piece K v (d+e) := by
  refine Submodule.span_induction (p := fun z _ => ⁅z,y⁆ ∈ piece K v (d+e))
    ?_ ?_ ?_ ?_ hx
  · intro z hz
    refine Submodule.span_induction (p := fun u _ => ⁅z,u⁆ ∈ piece K v (d+e))
      (fun u m => (Word.bracket hz m).mem K) ?_ ?_ ?_ hy
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro a b _ _ h k
      rw [lie_add]; exact Submodule.add_mem _ h k
    · intro t a _ h
      rw [lie_smul]; exact Submodule.smul_mem _ t h
  · rw [zero_lie]; exact Submodule.zero_mem _
  · intro a b _ _ h k
    rw [add_lie]; exact Submodule.add_mem _ h k
  · intro t a _ h
    rw [smul_lie]; exact Submodule.smul_mem _ t h

theorem exists_word (h : piece K v d ≠ ⊥) : ∃ x, Word v d x ∧ x ≠ 0 := by
  by_contra! e
  exact h (bot_unique (piece_le e))

theorem piece_nonneg (h : piece K v d ≠ ⊥) : 0 ≤ d := by
  obtain ⟨_,w,_⟩ := exists_word h
  exact w.nonneg

theorem piece_ne_zero (h : piece K v d ≠ ⊥) : d ≠ 0 := by
  obtain ⟨_,w,_⟩ := exists_word h
  exact w.nonempty

end QINilpotent.PaperII.Serre
