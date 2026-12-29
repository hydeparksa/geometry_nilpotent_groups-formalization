module

public import QINilpotent.PaperII.WittFrame.NullPair

/-! A pair of coordinate axes can be replaced by its null pair without changing the subspace generated together with the remaining axes. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {i j k t : I} {S T : Finset I}

namespace Two
variable {c : ℂ} (h : Two s i j c)
omit [Fintype I]

include h in
theorem recover (p : plus i j c ∈ P) (q : minus s i j c ∈ P) : axis i ∈ P ∧ axis j ∈ P := by
  have n : s.ε i / 2 ≠ 0 := div_ne_zero (left_ne_zero_of_mul_eq_one (s.sq i)) two_ne_zero
  have g : axis i - c • axis j ∈ P := (P.smul_mem_iff n).mp q
  constructor
  · apply (P.smul_mem_iff (two_ne_zero (α := ℂ))).mp
    rw [show (2:ℂ) • axis i = plus i j c + (axis i - c • axis j) by unfold plus; module]
    exact P.add_mem p g
  apply (P.smul_mem_iff (mul_ne_zero (two_ne_zero (α := ℂ)) h.coeff)).mp
  rw [show (2*c) • axis j = plus i j c - (axis i - c • axis j) by unfold plus; module]
  exact P.sub_mem p g

include h in
theorem replace (S : Finset I) : enlarge (plus i j c) (minus s i j c) (space S) =
    space (insert i (insert j S)) := by
  refine le_antisymm ?_ ?_
  · have a : axis i ∈ space (insert i (insert j S)) := axis_mem (by simp)
    have b : axis j ∈ space (insert i (insert j S)) := axis_mem (by simp)
    exact enlarge_le (Submodule.add_mem _ a (Submodule.smul_mem _ _ b))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ a (Submodule.smul_mem _ _ b)))
      (space_mono (by intro k e; simp [e]))
  have p := h.recover (mem_left _ _ (space S)) (mem_right _ _ _)
  apply space_le
  intro k e
  simp only [Finset.mem_insert] at e
  rcases e with rfl|rfl|e
  · exact p.1
  · exact p.2
  exact old_le _ _ (axis_mem e)

end Two

theorem space_univ : space (Finset.univ : Finset I) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun ℂ I).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  exact axis_mem (Finset.mem_univ _)

end QINilpotent.PaperII.Witt
