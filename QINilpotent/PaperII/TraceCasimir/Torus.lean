module

public import QINilpotent.PaperII.TraceCasimir.Integral

/-! Testing the kernel on simple coroots alone suffices, even if some of the simple factors act trivially. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι] [CharZero K]

omit [Fintype ι] in
theorem inactive_entry (a : s.H i = 0) (b : s.H j ≠ 0) : A.entry j i = 0 := by
  have n : i ≠ j := by intro e; exact b (e ▸ a)
  have e := s.hx i j
  rw [a,zero_lie] at e
  have t := (smul_eq_zero.mp e.symm).resolve_right (s.triple j b).e_ne_zero
  have u : A.bond i j = 0 := by simpa [Datum.entry,n] using t
  simp [Datum.entry,Ne.symm n,A.zero _ _ u]

omit [CharZero K] in
theorem torus_expression (h : x ∈ s.torus) : ∃ c : ι → K,
    (∀ i, s.H i = 0 → c i = 0) ∧ (∑ i, c i • s.H i) = x := by
  classical
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨fun i => if s.H i = 0 then 0 else c i,fun i k => ite_eq_left k,?_⟩
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : s.H i = 0 <;> simp [a]

theorem torus_test (p : PositiveDatum A) (f : L →ₗ⁅K⁆ M)
    (t : ∀ i, f (s.H i) = 0 → s.H i = 0)
    (h : x ∈ s.torus) (k : f x = 0) : x = 0 := by
  obtain ⟨c,z,rfl⟩ := s.torus_expression h
  have e : ∀ j, (∑ i, c i * (A.entry i j : K)) = 0 := by
    intro j
    by_cases b : s.H j = 0
    · apply Finset.sum_eq_zero
      intro i _
      by_cases a : s.H i = 0
      · rw [z i a,zero_mul]
      rw [s.inactive_entry b a,Int.cast_zero,mul_zero]
    have n : f (s.X j) ≠ 0 := by
      intro u
      apply b
      apply t
      rw [← (s.triple j b).lie_e_f,f.map_lie,u,zero_lie]
    have a : f ⁅∑ i, c i • s.H i,s.X j⁆ = 0 := by rw [f.map_lie,k,zero_lie]
    rw [sum_lie] at a
    simp only [smul_lie,s.hx,smul_smul,← Finset.sum_smul,map_smul] at a
    exact (smul_eq_zero.mp a).resolve_right n
  have m := Fintype.linearIndependent_iff.mp (p.rows K) c
    (by ext j; rw [Finset.sum_apply]; exact e j)
  simp [m]

end Chevalley

end QINilpotent.PaperII.Serre
