module

public import QINilpotent.PaperII.SymbolPresentationFree.Words

/-! Right-nested brackets span each positive homogeneous part of the free algebra. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

theorem gen_range (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    (generator E).range = part E 1 := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact part_one _
  apply Submodule.span_le.mpr
  intro f v
  have t {n} {f} (w : Monomial E n f) (p : n = 1) : f ∈ (generator E).range := by
    cases w with
    | single u => exact ⟨_,rfl⟩
    | bracket a b => have := a.positive; have := b.positive; omega
  exact t v rfl

theorem right_step (S : Submodule ℂ (Free E))
    (h : ∀ x, ∀ y ∈ part E q, ⁅generator E x,y⁆ ∈ S)
    {f g} (v : Monomial E j f) (u : g ∈ part E k) (s : j+k = q+1) : ⁅f,g⁆ ∈ S := by
  induction v generalizing k g with
  | single x =>
    have t : k = q := by omega
    exact h _ _ (t ▸ u)
  | bracket a b i l =>
    rw [lie_lie]
    exact S.sub_mem (i (part_bracket b.mem u) (by omega)) (l (part_bracket a.mem u) (by omega))

theorem right_span (t : 0 < q) (S : Submodule ℂ (Free E))
    (h : ∀ x, ∀ y ∈ part E q, ⁅generator E x,y⁆ ∈ S) : part E (q+1) ≤ S := by
  apply Submodule.span_le.mpr
  intro f u
  have v {n} {f} (w : Monomial E n f) (s : n = q+1) : f ∈ S := by
    cases w with
    | single => omega
    | bracket a b => exact right_step S h a b.mem s
  exact v u rfl

end SymbolComplex.Presentation

end QINilpotent.PaperII
