module

public import QINilpotent.PaperI.ExampleStrips.Projection

/-! The velocity and primitive rows on a given strip. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

theorem value (k : ℕ) (l : Dual ℝ Plane) :
    P.profile.displacement k l = R k • P.packet k (fun p => l (P.w k p)) := by
  rw [← P.scale k ((P.regular k).row l)]
  change scalar _ _ = scalar _ _
  apply congrArg (scalar P.L.μ)
  funext ω
  change l (R k • P.read k (P.w k) ω) = P.read k (fun p => R k * l (P.w k p)) ω
  by_cases hn : P.L.k ω = k <;> simp [read,hn]

theorem slope (k : ℕ) (v : V) (l : Dual ℝ Plane) :
    P.profile.velocity k v l = P.packet k (fun p => l (fderiv ℝ (P.w k) p v.1)) := by
  change scalar _ _ = scalar _ _
  apply congrArg (scalar P.L.μ)
  funext ω
  change l (P.dv k v ω) = _
  by_cases hn : P.L.k ω = k <;> simp [dv,read,hn]

theorem periodic (k : ℕ) (l : Dual ℝ Plane) :
    P.L.S.T (e.exp ((2*π*R k) • X)) (P.profile.displacement k l) =
      P.profile.displacement k l := by
  rw [P.value,map_smul,P.period k ((P.regular _).row l)]

theorem vertical_zero (k : ℕ) (l : Dual ℝ Plane) :
    P.profile.velocity k Z l = 0 := by
  rw [P.slope]
  apply Lp.ext
  refine (P.packet_ae _ ((direction _ (P.regular k)).row l)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  exact ae_of_all _ fun ω => by simp [read,show Z.1 = 0 from rfl]

end Pattern

end QINilpotent.PaperI.Examples.Strips
