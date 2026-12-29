module

public import QINilpotent.PaperII.Cubic.Relations
public import QINilpotent.PaperII.Parity.Corner

/-! The bidegree spaces are spanned by right-nested words with fixed letter
counts. Zero words may occur, but only a non-zero word contributes. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}

inductive Word (e : ExpChart G L) (x y : L) : ℤ → ℤ → L → Prop
  | left : Word e x y 1 0 x
  | right : Word e x y 0 1 y
  | first {a b : ℤ} {z : L} : Word e x y a b z → Word e x y (a+1) b (e.ad x z)
  | second {a b : ℤ} {z : L} : Word e x y a b z → Word e x y a (b+1) (e.ad y z)

noncomputable def part (e : ExpChart G L) (x y : L) (p : Parity.Degree) : Submodule ℝ L :=
  Submodule.span ℝ {z | Word e x y p.1 p.2 z}

theorem Word.positive (h : Word e x y a b z) : 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b := by
  induction h <;> omega

theorem Word.reverse (h : Word e x y a b z) : Word e y x b a z := by
  induction h with
  | left => exact .right
  | right => exact .left
  | first _ ih => exact .second ih
  | second _ ih => exact .first ih

theorem Word.mem (h : Word e x y a b z) : z ∈ part e x y (a,b) :=
  Submodule.subset_span h

theorem occurs : part e x y p ≠ ⊥ ↔ ∃ z, Word e x y p.1 p.2 z ∧ z ≠ 0 := by
  constructor
  · intro h
    by_contra! no
    apply h
    exact bot_unique (Submodule.span_le.mpr fun z hz => (Submodule.mem_bot ℝ).mpr (no z hz))
  rintro ⟨z,h,n⟩ eq
  have m : z ∈ part e x y p := h.mem
  rw [eq,Submodule.mem_bot] at m
  exact n m

theorem predecessor (h : part e x y (a,b) ≠ ⊥) (d : 1 < a+b) :
    part e x y (a-1,b) ≠ ⊥ ∨ part e x y (a,b-1) ≠ ⊥ := by
  obtain ⟨z,w,nz⟩ := occurs.mp h
  change Word e x y a b z at w
  induction w with
  | left | right => omega
  | first w =>
    rw [add_sub_cancel_right]
    exact .inl (occurs.mpr ⟨_,w,fun t => nz (by rw [t,map_zero])⟩)
  | second w =>
    rw [add_sub_cancel_right]
    exact .inr (occurs.mpr ⟨_,w,fun t => nz (by rw [t,map_zero])⟩)

end QINilpotent.PaperII.Bigrading
