module

public import QINilpotent.PaperII.Bigrading.FirstRow

/-! Collect the dimensions with multiplicity. The predecessor property is
just the first bracket of a non-zero word. The first row ends precisely
when the iterated adjoint vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}
    [FiniteDimensional ℝ L] {P : Multiset Parity.Degree}

structure Profile (e : ExpChart G L) (x y : L) (P : Multiset Parity.Degree) : Prop where
  count : ∀ a b, P.count (a,b) = finrank ℝ (part e x y (a,b))

theorem Profile.mem (h : Profile e x y P) :
    p ∈ P ↔ part e x y p ≠ ⊥ := by
  obtain ⟨a,b⟩ := p
  rw [← Multiset.count_pos,h.count]
  exact Submodule.one_le_finrank_iff

theorem Profile.positive (h : Profile e x y P) : Positive P := by
  intro p hp
  obtain ⟨_,w,_⟩ := occurs.mp (h.mem.mp hp)
  exact w.positive

theorem Profile.generated (h : Profile e x y P) : Generated P := by
  intro a b m d
  rw [h.mem,h.mem]
  exact predecessor (h.mem.mp m) d

omit [FiniteDimensional ℝ L] in
theorem part_reverse (e : ExpChart G L) (x y : L) (a b : ℤ) :
    part e y x (a,b) = part e x y (b,a) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> intro z hz <;>
    exact (Word.reverse hz).mem

omit [FiniteDimensional ℝ L] in
theorem Profile.reverse (h : Profile e x y P) (s : ∀ i j, P.count (i,j) = P.count (j,i)) :
    Profile e y x P where
  count a b := by rw [part_reverse,s,h.count]

omit [FiniteDimensional ℝ L] in
theorem persists {m n : ℕ} (h : row e x y m ≠ 0) (k : n ≤ m) : row e x y n ≠ 0 := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih fun t => h (by rw [row,t,map_zero])

include law

theorem Profile.first (h : Profile e x y P) :
    ((n:ℤ),1) ∈ P ↔ row e x y n ≠ 0 := by
  rw [h.mem,first_row law,ne_eq,Submodule.span_singleton_eq_bot]

theorem Profile.cubic (h : Profile e x y P) (edge : Edge P 2) : Cubic.Relation e x y := by
  have miss : ((↑(3:ℕ):ℤ),1) ∉ P := by rw [← Multiset.count_eq_zero,edge.row]; decide
  change row e x y 3 = 0
  exact not_not.mp (mt (h.first law).mpr miss)

end QINilpotent.PaperII.Bigrading
