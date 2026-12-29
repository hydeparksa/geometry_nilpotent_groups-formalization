module

public import QINilpotent.PaperII.Strings.Ladder

/-! A string ends because distinct levels have different
eigenvalues. Its length determines the weight at the top. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {E F H : Module.End ℝ W} {u v : W} {q : ℝ} {k n : ℕ}
variable [FiniteDimensional ℝ W]

theorem Ladder.last (p : Ladder F E H) (h : H u = q • u) (n : u ≠ 0) :
    ∃ k : ℕ, (F ^ k) u ≠ 0 ∧ (F ^ (k+1)) u = 0 := by
  by_contra! h'
  have nz (k : ℕ) : (F ^ k) u ≠ 0 := by
    induction k with
    | zero => simpa
    | succ k ih => exact h' k ih
  have inj : Function.Injective (fun k : ℕ => q - 2 * k) := by
    intro k l e
    exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ two_ne_zero (sub_right_inj.mp e))
  apply (Set.infinite_range_of_injective inj)
  refine H.finite_hasEigenvalue.subset ?_
  rintro _ ⟨k,rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (x := (F ^ k) u) ⟨Module.End.mem_eigenspace_iff.mpr (p.weight h k),nz k⟩

theorem Ladder.top (p : Ladder F E H) (h : H u = q • u) (z : E u = 0) (n : u ≠ 0) :
    ∃ k : ℕ, q = k ∧ (F ^ k) u ≠ 0 ∧ (F ^ (k+1)) u = 0 := by
  obtain ⟨k,a,b⟩ := p.last h n
  refine ⟨k,?_,a,b⟩
  have e := p.string h z k
  rw [b,map_zero] at e
  have m := (smul_eq_zero.mp e.symm).resolve_right a
  exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left (by positivity))

theorem Ladder.integral (p : Ladder F E H) (h : H u = q • u) (n : u ≠ 0) :
    ∃ j : ℤ, q = j := by
  have w : (-H) u = (-q) • u := by rw [LinearMap.neg_apply,h,neg_smul]
  obtain ⟨k,a,b⟩ := p.opposite.last w n
  rw [step] at b
  have t := p.opposite.weight w k
  rw [LinearMap.neg_apply,neg_eq_iff_eq_neg,← neg_smul] at t
  obtain ⟨l,m,_⟩ := p.top t b a
  refine ⟨(l : ℤ) - 2*k,?_⟩
  push_cast
  linarith

end QINilpotent.PaperII.Strings
