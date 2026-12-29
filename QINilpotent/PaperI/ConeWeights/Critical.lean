module

public import QINilpotent.PaperI.ConeWeights.Least

/-! A letter of weight above the critical value has zero diagonal Hessian. On the critical block any remaining obstruction is seen by a commutator. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {M ι V Z : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {F : Components V Z M} {X : V → End ℂ M} {t : Triple V Z} {d : ℕ}
    (f : Flag.Frame t ι)

def Frozen (t : Triple V Z) (F : Components V Z M) (X : V → End ℂ M) :=
  ∀ x, PurePower F X x → ∀ l y, t.T (sample F l) x y = 0

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem square_bound {x : V} {s : ℚ} (h : x ∈ f.high s) {i : ι}
    (n : t.T (f.e i) (f.e i) x ≠ 0) : ∃ k, f.e.repr x k ≠ 0 ∧
      s ≤ f.w k ∧ f.w i + f.w i + f.w k ≤ 2 := by
  obtain ⟨k,u,v⟩ := supported_test f.e (t.T (f.e i) (f.e i)) n
  exact ⟨k,u,f.high_mem.mp h _ u,f.upper v⟩

omit [FiniteDimensional ℝ Z] [IsScalarTower ℝ ℂ M] in
theorem above_critical (sys : F.solves t X) {s b : ℚ} (eq : s + b + b = 2)
    (floor : ∀ l, sample F l ∈ f.high s) (i : ι) (h : b < f.w i) :
    PurePower F X (f.e i) := by
  apply square_power sys
  intro l
  by_contra n
  obtain ⟨k,_,u,v⟩ := square_bound f (floor l) n
  linarith

theorem critical [Finite ι] (sys : F.solves t X) (c : central X d)
    (fix : Frozen t F X) {s b : ℚ} (eq : s + b + b = 2) (lt : s < 1)
    (floor : ∀ l, sample F l ∈ f.high s) (i : ι) (h : b ≤ f.w i) :
    PurePower F X (f.e i) := by
  rcases h.eq_or_lt with he | l
  · let J := {k : ι // f.w k = b}
    let v := fun j : J => f.e j.val
    suffices ∀ j, PurePower F X (v j) from this ⟨i,he.symm⟩
    apply block_powers sys c
    intro m silent a
    by_contra n
    obtain ⟨k,u,p,q⟩ := square_bound f (floor m) (i := a.val) n
    have r : f.w k = s := by linarith [a.property]
    have w : sample F m ∈ f.high (f.w k) := by rw [r]; exact floor m
    obtain ⟨j,l,e,z⟩ := least_test f u (r.trans_lt lt) w
    have y : f.w j ≤ b := le_of_not_gt fun hj =>
      z (fix _ (above_critical f sys eq floor _ hj) m _)
    have t' : f.w l ≤ b := le_of_not_gt fun hl =>
      z (by rw [t.skew,fix _ (above_critical f sys eq floor _ hl) m _,neg_zero])
    exact z (silent ⟨j,by linarith⟩ ⟨l,by linarith⟩)
  · exact above_critical f sys eq floor i l

end QINilpotent.PaperI.Cones
