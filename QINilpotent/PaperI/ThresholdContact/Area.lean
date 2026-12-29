module

public import QINilpotent.PaperI.ExampleHeis.Ordinary

/-! The alternating cut pairing is determined by one off-diagonal entry. A known primitive for any scalar row recovers that entry. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Action H E} {α : V →ₗ[ℝ] Values Plane E} (B : V →ₗ[ℝ] ℝ)
    {M : Space S} {p : Values Plane E} (h : Plain e M α p)

include h

theorem swap (a : V) (f g : Dual ℝ Plane) :
    ⟪p f, α a g⟫ = -⟪p g, α a f⟫ := by
  have he := ((h g).2 a).skew ((h f).2 a)
  rwa [M.symm,M.eq (h f).1,real_inner_comm,← M.symm,M.eq (h g).1] at he

theorem diagonal (a : V) (f : Dual ℝ Plane) : ⟪p f,α a f⟫ = 0 := by
  linarith [swap h a f f]

theorem area_mark (a : V) :
    marking B O.γ p α a = B a + ⟪p π₁,α a π₂⟫ := by
  rw [marking_apply,pairing,swap h a π₂ π₁,smul_eq_mul]
  ring

theorem first (a : V) (l : Dual ℝ Plane) :
    ⟪p l,α a π₂⟫ = l (1,0) * (marking B O.γ p α a - B a) := by
  rw [area_mark B h,row l,map_add,map_smul,map_smul,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,diagonal h]
  simp [π₁,π₂]

theorem second (a : V) (l : Dual ℝ Plane) :
    ⟪p l,α a π₁⟫ = -l (0,1) * (marking B O.γ p α a - B a) := by
  rw [area_mark B h,row l,map_add,map_smul,map_smul,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,diagonal h,swap h a π₂ π₁]
  simp [π₁,π₂]

end Contact

end Threshold

end QINilpotent.PaperI
