module

public import QINilpotent.PaperII.SimpleSystem.Basis

/-! The simple pairs generate. Descend in the positive cone and apply the same proof with both signs reversed. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable [Fintype ι]

theorem PositiveDatum.reduce (p : PositiveDatum A) (n : d ≠ 0) (h : 0 ≤ d) :
    ∃ i, 0 < mark A i d ∧ unit i ≤ d := by
  obtain ⟨i,t⟩ : ∃ i, 0 < d i * mark A i d := by
    by_contra! e
    exact n (p d e)
  have k : 0 ≤ d i := h i
  have a : 0 < d i := lt_of_le_of_ne k (fun e => by rw [← e,zero_mul] at t; exact t.false)
  refine ⟨i,pos_of_mul_pos_right t k,?_⟩
  intro j
  by_cases b : j = i
  · subst j
    rw [unit_apply,ite_eq_left rfl]
    exact Int.add_one_le_of_lt a
  rw [unit_apply,ite_eq_right b]
  exact h j

namespace Chevalley
variable (s : Chevalley K A L) [FiniteDimensional K L] [CharZero K]

theorem positive_generated (p : PositiveDatum A) (n : ∀ i, s.H i ≠ 0)
    (z : s.space 0 ≤ s.torus) {d : ι → ℤ} {x : L} (h : 0 ≤ d) (m : x ∈ s.space d) :
    x ∈ s.generated := by
  by_cases b : d = 0
  · subst d
    have e : s.torus ≤ s.generated.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact s.H_mem i
    exact e (z m)
  obtain ⟨i,a,k⟩ := p.reduce b h
  apply s.generated_of_opposite (n i) a ((s.mem_space.mp m) i)
  exact positive_generated p n z (sub_nonneg.mpr k) (s.lowered m i)
termination_by (height d).toNat
decreasing_by
  have l : height (unit i) ≤ height d := Finset.sum_le_sum (fun j _ => k j)
  rw [height_unit] at l
  have r : height (d - unit i) = height d - 1 := by
    rw [height,Pi.sub_def,Finset.sum_sub_distrib]
    exact congrArg (height d - ·) (height_unit i)
  rw [r]
  omega

theorem IsBasis.generates {s : Chevalley K A L} (b : s.IsBasis) (p : PositiveDatum A) :
    s.generated = ⊤ := by
  have t : (⨆ d, s.space d) ≤ s.generated.toSubmodule := by
    apply iSup_le
    intro d
    by_cases e : s.space d = ⊥
    · rw [e]; exact bot_le
    intro x h
    rcases b.signs d e with pos|neg
    · exact s.positive_generated p b.regular b.zero pos h
    have z : s.swap.space 0 ≤ s.swap.torus := by
      rw [s.swap_torus,← neg_zero (G := ι → ℤ),s.swap_space]
      exact b.zero
    have k : x ∈ s.swap.space (-d) := by rwa [s.swap_space]
    rw [← s.swap_generated]
    exact s.swap.positive_generated p (fun i => neg_ne_zero.mpr (b.regular i)) z
      (neg_nonneg.mpr neg) k
  rw [b.spans] at t
  exact top_unique (fun _ _ => t trivial)

end Chevalley

end QINilpotent.PaperII.Serre
