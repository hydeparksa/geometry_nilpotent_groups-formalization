module

public import QINilpotent.PaperI.PowerSymbol.Parts

/-! The complex symbol of the limiting ordered Hessian has trivial kernel at every nonzero frequency. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open PaperII.Weak Estimates PaperII.FiniteType

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}
variable (b : Basis τ ℝ Z) [Fintype κ]

variable {f} (h : Marks f x w)
include h

theorem Marks.injective : injectiveSymbols (range (leadingRow (w := w) f b x)) := by
  intro χ hχ u hu
  have E (a : Test w f.w τ) : symbol χ u (leadingRow f b x a) = 0 := hu _ (mem_range_self a)
  have z (p : Dual ℝ ℂ) : vector f u p = 0 := by
    refine h.vanish (symbol_symmetric E p) (symbol_kernel E p) ?_
    by_cases q : ∃ i, w i = 1/2 ∧ χ i ≠ 0
    · obtain ⟨i,hi,ne⟩ := q
      left
      intro k hk
      have m := E (.first i k hi hk)
      simp only [leadingRow,symbol_term,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one] at m
      rw [coord_vector,(mul_eq_zero.mp m).resolve_left ne,map_zero]
    · push Not at q
      right
      intro i j hi _
      apply b.ext_elem
      intro c
      have m := symbol_second E p i j c
      rw [q i hi,mul_zero,zero_mul,map_zero,zero_add] at m
      rw [map_zero,zero_apply]
      exact m
  obtain ⟨i,hi⟩ : ∃ i, χ i ≠ 0 := Function.ne_iff.mp hχ
  funext a
  change u a = 0
  cases a with
  | inl k =>
    apply (forall_dual_apply_eq_zero_iff ℝ _).mp
    intro p
    rw [← coord_vector f u p k,z p,map_zero]
  | inr c =>
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hi hi)
    apply (forall_dual_apply_eq_zero_iff ℝ _).mp
    intro p
    have e := symbol_second E p i i c
    simpa [z p] using e

end QINilpotent.PaperI.Powers
