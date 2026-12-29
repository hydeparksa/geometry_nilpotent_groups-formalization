module

public import QINilpotent.PaperI.WordRates.Linear

/-! Compact alphabets. Subtracting one from the length makes both halves at most half as large even for odd lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] {B : Set A}

namespace Alphabet

def point (w : List B) : A := (w.map Subtype.val).prod

theorem mem (w : List B) : point w ∈ B^w.length := by
  induction w with
  | nil => simp [point]
  | cons a w ih =>
    rw [List.length_cons,pow_succ']
    exact Set.mul_mem_mul a.property ih

theorem represent {n : ℕ} {a : A} (h : a ∈ B^n) :
    ∃ w : List B, w.length = n ∧ point w = a := by
  induction n generalizing a with
  | zero =>
    simp at h
    exact ⟨[],rfl,by simp [point,h]⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp h
    obtain ⟨w,hw,rfl⟩ := ih hy
    exact ⟨⟨x,hx⟩ :: w,by simp [hw],rfl⟩

noncomputable def halve (O : Origins μ A) (B : Set A) : Bisection μ (List B) where
  size w := ((w.length - 1 : ℕ) : ℝ)
  nonneg _ := by positivity
  left w := w.take (w.length / 2)
  right w := w.drop (w.length / 2)
  first w := by
    rw [List.length_take,le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show (min (w.length / 2) w.length - 1) * 2 ≤ w.length - 1 by omega)
  second w := by
    rw [List.length_drop,le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show (w.length - w.length / 2 - 1) * 2 ≤ w.length - 1 by omega)
  shift w := O.move (point (w.take (w.length / 2)))
  mp _ := O.mp _

theorem split (O : Origins μ A) (w : List B) :
    point ((halve O B).left w) * point ((halve O B).right w) = point w := by
  dsimp only [point,halve]
  rw [← List.prod_append,← List.map_append,List.take_append_drop]

end Alphabet

end QINilpotent.PaperI.Geometry
