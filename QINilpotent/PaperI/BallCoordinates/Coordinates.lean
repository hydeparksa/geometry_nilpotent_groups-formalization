module

public import QINilpotent.PaperI.ScaleTheorem.Theorem

/-! The two changes of coordinates at a dyadic scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

noncomputable def normal (n : ℕ) (g : G) := P.dil (dy n) (e.exp.symm g)

noncomputable def atScale (n : ℕ) (x : L) := Cocycle.arg P (dy n) x

theorem normal_cont (n : ℕ) : Continuous (P.normal n) :=
  (P.dil _).continuous_of_finiteDimensional.comp e.exp.symm.continuous

omit [FiniteDimensional ℝ L] in
theorem normal_atScale (n : ℕ) (x : L) : P.normal n (P.atScale n x) = x := by
  rw [normal,atScale,Cocycle.arg,e.exp.symm_apply_apply,P.cancel (dy_pos _).ne']

omit [FiniteDimensional ℝ L] in
theorem atScale_normal (n : ℕ) (g : G) : P.atScale n (P.normal n g) = g := by
  rw [atScale,Cocycle.arg,normal,P.inv_cancel (dy_pos _).ne',e.exp.apply_symm_apply]

omit [FiniteDimensional ℝ L] in
theorem normal_one (n : ℕ) : P.normal n 1 = 0 := by
  rw [normal,← e.zero,e.exp.symm_apply_apply,map_zero]

omit [FiniteDimensional ℝ L] in
theorem normal_inv (n : ℕ) (g : G) : P.normal n g⁻¹ = -(P.normal n g) := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  rw [normal,normal,← e.neg,e.exp.symm_apply_apply,e.exp.symm_apply_apply,map_neg]

theorem normal_mul (n : ℕ) (g h : G) :
    P.normal n (g*h) = P.prod (dy n) (P.normal n g) (P.normal n h) := by
  simp only [normal,P.prod_scale (dy_pos n).ne',ExpChart.product,e.exp.apply_symm_apply]

theorem normal_step (n : ℕ) (g h : G) :
    P.normal (n+1) (g*h) =
      P.dil (1/2) (P.prod (dy n) (P.normal n g) (P.normal n h)) := by
  rw [← P.normal_mul,normal,normal,P.dil_dil,dy_step]

end Split

end QINilpotent.PaperI.Scaling
