module

public import QINilpotent.PaperI.MovingRaise.Rows

/-! Triangularity modulo the common kernel is preserved by composition and inversion. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)

variable {f} [Fintype ι] {A B : Module.End ℝ V}

namespace Triangular

omit [Fintype ι] in
theorem one : Triangular f 1 := fun _ _ _ => rfl

theorem common (h : Triangular f A) {x : V} (hx : x ∈ τ.common) : A x ∈ τ.common := by
  apply common_of_rows f
  intro i
  suffices row f i (A x) - row f i x = 0 by rw [sub_eq_zero.mp this,row_zero f _ hx]
  by_contra hn
  obtain ⟨j,hj,hne⟩ := f.layer_test ((row f i).comp A - row f i)
    (f.first_le (τ.common_le_first hx)) hn
  exact hne (sub_eq_zero.mpr (h i j ((f.bounds i).2.trans_eq hj.symm)))

theorem same (h : Triangular f A) (i : ι) (x : V)
    (hx : ∀ j, f.w j < f.w i → row f j x = 0) : row f i (A x) = row f i x := by
  apply sub_eq_zero.mp
  apply lower_zero f ((row f i).comp A - row f i) _ i _ x hx
  · intro y hy
    rw [LinearMap.sub_apply,LinearMap.comp_apply,row_zero f _ (h.common hy),
      row_zero f _ hy,sub_self]
  · intro j hj
    exact sub_eq_zero.mpr (h i j hj)

theorem mul (ha : Triangular f A) (hb : Triangular f B) : Triangular f (A * B) := by
  intro i j le
  rw [mul_apply_eq_comp,ha.same,hb i j le]
  intro k hk
  have lt := hk.trans_le le
  rw [hb k j lt.le,row_off f lt.ne]

theorem inverse {U : V ≃ₗ[ℝ] V} (h : Triangular f U.toLinearMap) :
    Triangular f U.symm.toLinearMap := by
  intro i j le
  generalize he : (lower f i).card = a
  induction a using Nat.strong_induction_on generalizing i with
  | ind a ih =>
    have e₀ (k : ι) (hk : f.w k < f.w i) : row f k (U.symm (f.e j)) = 0 := by
      have lt := hk.trans_le le
      exact (ih _ ((lower_lt f hk).trans_eq he) k lt.le rfl).trans (row_off f lt.ne)
    exact (h.same i _ e₀).symm.trans (congrArg (row f i) (U.apply_symm_apply _))

omit [Fintype ι] in
theorem vanish (h : Triangular f A) {i j : ι} (lt : f.w i < f.w j) :
    row f i (A (f.e j)) = 0 := (h i j lt.le).trans (row_off f lt.ne)

end Triangular

end QINilpotent.PaperI.Moving
