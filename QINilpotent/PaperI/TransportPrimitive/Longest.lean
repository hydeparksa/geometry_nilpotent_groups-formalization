module

public import QINilpotent.PaperI.TransportForms.Action

/-! A longest nonzero successive composition in an invariant row space. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection

variable {U L : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {r : L → Module.End ℝ U} {B : Submodule ℝ (Dual ℝ U)}
    {l : Dual ℝ U}

theorem Compatible.longest (h : Compatible T r)
    (stable : ∀ X, ∀ l ∈ B, l.comp (r X) ∈ B)
    (hl : l ∈ B) (nz : l ≠ 0) : ∃ f ∈ B, f ≠ 0 ∧ ∀ X, f.comp (r X) = 0 := by
  obtain ⟨k,hk⟩ := h.nilpotent
  have stop (w : List L) (hw : k ≤ w.length) : l.comp (w.map r).prod = 0 := by
    rw [hk w hw,LinearMap.comp_zero]
  clear hk
  induction k generalizing l with
  | zero =>
    have e := stop [] (Nat.zero_le _)
    exact (nz e).elim
  | succ k ih =>
    by_cases fixed : ∀ X, l.comp (r X) = 0
    · exact ⟨l,hl,nz,fixed⟩
    obtain ⟨X,hX⟩ := not_forall.mp fixed
    refine ih (stable X l hl) hX fun w hw => ?_
    have e := stop (X::w) (Nat.succ_le_succ hw)
    rw [List.map_cons,List.prod_cons] at e
    exact e

end QINilpotent.PaperI.Transport
