module

public import QINilpotent.Common.LocalOneParameter.Powers

/-! The addition identity on a line follows first for rational ratios of the parameters by clearing denominators, and then for all real ratios by continuity. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {f : E → G}
    {o : Origin E G}
    (a : o.Based f 0 (ContinuousLinearMap.id ℝ E))
    (sq : ∀ z, f ((2:ℝ) • z) = f z * f z)

namespace Origin.Based

variable [FiniteDimensional ℝ E]
include a sq

theorem ratio (x : E) (q : ℚ) :
    f (((1:ℝ) + q) • x) = f x * f ((q:ℝ) • x) := by
  let y := (q.den : ℝ)⁻¹ • x
  have n : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have d : ((q.den:ℤ):ℝ) • y = x := by
    simp only [y,Int.cast_natCast,smul_smul,mul_inv_cancel₀ n,one_smul]
  have u : (q.num:ℝ) • y = (q:ℝ) • x := by
    rw [Rat.cast_def,div_eq_mul_inv,mul_smul]
  have t := a.int_smul sq y ((q.den:ℤ) + q.num)
  rw [Int.cast_add,add_smul,d,u,zpow_add,← a.int_smul sq,← a.int_smul sq,d,u] at t
  rwa [add_smul,one_smul]

variable [T2Space G] [IsTopologicalGroup G]

theorem line (hf : Continuous f) (x : E) (s t : ℝ) :
    f ((s+t) • x) = f (s • x) * f (t • x) := by
  by_cases hs : s = 0
  · rw [hs,zero_add,zero_smul,a.one,one_mul]
  let y := s • x
  have h : (fun r : ℝ => f ((1+r) • y)) = (fun r : ℝ => f y * f (r • y)) := by
    refine Rat.denseRange_cast.equalizer
      (hf.comp ((continuous_const.add continuous_id).smul continuous_const))
      (continuous_const.mul (hf.comp (continuous_id.smul continuous_const))) ?_
    exact funext (a.ratio sq y)
  have he := congrFun h (t/s)
  dsimp only [y] at he
  rw [smul_smul,smul_smul,add_mul,one_mul,div_mul_cancel₀ _ hs] at he
  exact he

end Origin.Based

end QINilpotent.SmoothExp
