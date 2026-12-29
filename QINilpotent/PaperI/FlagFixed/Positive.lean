module

public import QINilpotent.PaperI.FlagFixed.Cube

/-! Cyclicity and the strict parameter inequality exclude truncation of any row at zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z]
namespace Trial
variable (t : Triple V Z) {θ : ℝ} (u : Trial V)

theorem compare (h : 0 < θ) (l : θ < 1)
    (a : ∀ x, u.a x ≤ (u.response t θ).val x)
    {x y z : V} (n : t.T y z x ≠ 0) : θ * (u.a y + u.a z) < 1 := by
  by_cases p : 0 < u.a y
  · have v := a y
    rw [u.exact_at t θ (p.trans_le v)] at v
    have d := u.le_cost t θ n
    have q := mul_nonneg h.le (u.bound x).1
    linarith [mul_lt_of_lt_one_left p l]
  · have v := le_of_not_gt p
    have d : u.a y + u.a z ≤ 1 := by linarith [(u.bound z).2]
    exact (mul_le_of_le_one_right h.le d).trans_lt l

theorem positive (h : 0 < θ) (l : θ < 1)
    (a : ∀ x, u.a x ≤ (u.response t θ).val x) (x : V) :
    0 < (u.response t θ).val x := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply sub_pos.mpr
  rcases u.realise t θ x with e | ⟨y,z,n,e⟩
  · exact e.trans_lt zero_lt_one
  rw [← e]
  by_cases q : t.T y z x = 0
  · have nz : t.T z y x ≠ 0 := by
      intro r
      have c := t.cyclic x y z
      rw [q,t.skew z,r,neg_zero,add_zero,add_zero] at c
      exact n c
    rw [add_comm]
    exact compare t u h l a nz
  · exact compare t u h l a q

theorem as_balance (h : 0 < θ) (l : θ < 1)
    (a : ∀ x, u.a x ≤ (u.response t θ).val x)
    (g : ∀ x y, u.a x - u.a y ≤ max 0
      ((u.response t θ).val x - (u.response t θ).val y)) :
    ∃ p : Balance t, p.θ = θ ∧ p.a = u.a ∧ p.b = u.response t θ := by
  have v (x : V) := u.exact_at t θ (u.positive t h l a x)
  refine ⟨⟨θ,h,l,u.response t θ,u.a,g,?_,?_⟩,rfl,rfl,rfl⟩
  · intro x y z n
    rw [v]
    linarith [u.le_cost t θ n]
  · intro x k
    rw [v] at k ⊢
    rcases u.realise t θ x with e | ⟨y,z,n,e⟩
    · linarith
    · exact ⟨y,z,n,by linarith⟩

end Trial

end QINilpotent.PaperI.Flag
