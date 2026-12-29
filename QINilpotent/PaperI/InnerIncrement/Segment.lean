module

public import QINilpotent.PaperI.InnerIncrement.Backwards

/-! Integrate the transported velocity on the exponential segment. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Action G E}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)

namespace Parallel
variable (hS : S.Strong) (α : L →ₗ[ℝ] V →ₗ[ℝ] E)

noncomputable def along (S : Action G E) (x : L) (v : V) (t : ℝ) :=
  S.T (e.exp (t • x)) (α x (R.T (e.exp (t • x))⁻¹ v))

include hS in
theorem cont_along (x : L) (v : V) : Continuous (R.along α S x v) := by
  let T (t : ℝ) := (S.T (e.exp (t • x))).toLinearMap.comp (α x)
  have he : Continuous (fun t : ℝ => e.exp (t • x)) :=
    e.exp.continuous.comp (continuous_id.smul continuous_const)
  exact continuous_pair (T := T) (w := fun t => R.T (e.exp (t • x))⁻¹ v)
    (fun z => (hS (α x z)).comp he) (fun f => (R.continuous v f).comp he.inv)

noncomputable def c (S : Action G E) (g : G) (v : V) :=
  ∫ t : ℝ in 0..1, R.along α S (e.exp.symm g) v t

noncomputable def m (S : Action G E) (g : G) (v : V) := R.c α S g (R.T g v)

omit [FiniteDimensional ℝ V] in
theorem line (x : L) (v : V) (t : ℝ) :
    R.c α S (e.exp (t • x)) v = ∫ s : ℝ in 0..t, R.along α S x v s := by
  rw [c,e.exp.symm_apply_apply]
  have he (s : ℝ) : R.along α S (t • x) v s = t • R.along α S x v (s*t) := by
    simp only [along,smul_smul,map_smul,LinearMap.smul_apply]
  simp only [he]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_right (R.along α S x v),zero_mul,one_mul]

include hS in
theorem derivative [CompleteSpace E] (x : L) (v : V) :
    HasDerivAt (fun t : ℝ => R.c α S (e.exp (t • x)) v) (α x v) 0 := by
  have hc := R.cont_along hS α x v
  simpa only [line,show R.along α S x v 0 = α x v by
    rw [along,zero_smul,e.zero,S.one,inv_one,map_one,one_apply_eq_self]]
    using intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (0:ℝ) 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end Parallel

end QINilpotent.PaperI.Mark
