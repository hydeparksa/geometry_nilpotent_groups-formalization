module

public import QINilpotent.PaperII.SerreGrading.Piece

/-! No multiple of a simple degree occurs. Each simple component is a genuine line. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    [DecidableEq ι] {d e f : ι → ℤ} {v : ι → L}

theorem Word.ray (w : Word v d x) (t : ∀ j, j ≠ i → d j = 0) :
    x = 0 ∨ d = unit i ∧ x = v i := by
  induction w with
  | letter j =>
    have e : j = i := by
      by_contra n
      simpa using t j n
    subst j
    exact .inr ⟨rfl,rfl⟩
  | @bracket d e x y hx hy a b =>
    have vanish (j) (n : j ≠ i) : d j = 0 ∧ e j = 0 := by
      have u : 0 ≤ d j := hx.nonneg j
      have v : 0 ≤ e j := hy.nonneg j
      have f : d j + e j = 0 := t j n
      omega
    left
    rcases a (fun j n => (vanish j n).1) with rfl|⟨_,rfl⟩
    · exact zero_lie _
    rcases b (fun j n => (vanish j n).2) with rfl|⟨_,rfl⟩
    · exact lie_zero _
    exact lie_self _

theorem away (h : piece K v d ≠ ⊥) (n : d ≠ unit i) : ∃ j, j ≠ i ∧ 0 < d j := by
  obtain ⟨x,w,nx⟩ := exists_word h
  by_contra! p
  have t := w.ray (i := i) fun j a => le_antisymm (p j a) (w.nonneg j)
  exact n (t.resolve_left nx).1

theorem simple_piece (K : Type*) [Field K] [LieAlgebra K L] (v : ι → L) (i : ι) :
    piece K v (unit i) = K ∙ v i := by
  refine le_antisymm (piece_le ?_) (Submodule.span_le.mpr (singleton_subset_iff.mpr (letter_mem K v i)))
  intro x w
  rcases w.ray (i := i) (fun j h => by simp [h]) with rfl|⟨_,rfl⟩
  · exact Submodule.zero_mem _
  exact Submodule.mem_span_singleton_self _

noncomputable abbrev slice (K : Type*) [Field K] (A : Datum ι) (d : ι → ℤ) :=
  piece K (gen K A) d

theorem simple_dimension (K : Type*) [Field K] (A : Datum ι) (i : ι) :
    finrank K (slice K A (unit i)) = 1 := by
  rw [slice,simple_piece]
  exact finrank_span_singleton (gen_ne K A i)

end QINilpotent.PaperII.Serre
