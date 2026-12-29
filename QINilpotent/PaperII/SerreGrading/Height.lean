module

public import QINilpotent.PaperII.SerreGrading.Direct

/-! At a bounded height there are only finitely many possible bracket words. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    [DecidableEq ι] {d e f : ι → ℤ} {v : ι → L}
variable [Fintype ι]

def height (d : ι → ℤ) := ∑ i, d i

omit [DecidableEq ι] in
theorem height_add (d e : ι → ℤ) : height (d+e) = height d + height e :=
  Finset.sum_add_distrib

@[simp] theorem height_unit (i : ι) : height (unit i) = 1 := by
  simp [height]

theorem Word.height_pos (w : Word v d x) : 0 < height d := by
  obtain ⟨i,h⟩ := w.occurs
  exact Finset.sum_pos' (fun j _ => w.nonneg j) ⟨i,Finset.mem_univ _,h⟩

theorem height_pos (h : piece K v d ≠ ⊥) : 0 < height d := by
  obtain ⟨_,w,_⟩ := exists_word h
  exact w.height_pos

theorem bounded_words (v : ι → L) (n : ℕ) :
    ∃ S : Set L, S.Finite ∧ ∀ d x, Word v d x → height d ≤ n → x ∈ S := by
  induction n with
  | zero =>
    exact ⟨∅,finite_empty,fun d x w h => False.elim (by have := w.height_pos; omega)⟩
  | succ n ih =>
    obtain ⟨S,fin,m⟩ := ih
    refine ⟨range v ∪ image2 (fun x y => ⁅x,y⁆) S S,
      (finite_range v).union (fin.image2 _ fin),?_⟩
    rintro d x w h
    cases w with
    | letter i => exact .inl ⟨i,rfl⟩
    | bracket a b =>
      rw [height_add] at h
      have := a.height_pos
      have := b.height_pos
      exact .inr (mem_image2_of_mem (m _ _ a (by omega)) (m _ _ b (by omega)))

instance finite_piece (K : Type*) [Field K] [LieAlgebra K L] (v : ι → L) (d : ι → ℤ) :
    FiniteDimensional K (piece K v d) := by
  obtain ⟨S,f,m⟩ := bounded_words v (height d).toNat
  have := FiniteDimensional.span_of_finite K f
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span K S)
  exact piece_le (fun _ w => Submodule.subset_span (m _ _ w (by omega)))

theorem dimension_pos : 0 < finrank K (piece K v d) ↔ piece K v d ≠ ⊥ :=
  Nat.pos_iff_ne_zero.trans (not_congr Submodule.finrank_eq_zero)

end QINilpotent.PaperII.Serre
