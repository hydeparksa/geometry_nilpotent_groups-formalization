module

public import QINilpotent.PaperI.InnerIncrement.Product

/-! Translation along a one-parameter subgroup and cancellation of the row derivative. -/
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

omit [FiniteDimensional ℝ V] in
theorem backward (a : L) (v : V) (t : ℝ) (f : Dual ℝ V) :
    HasDerivAt (fun r : ℝ => f (R.T (e.exp (r • a))⁻¹ v))
      (f (-s.s a (R.T (e.exp (t • a))⁻¹ v))) t := by
  have hh := R.der (-a) (R.T (e.exp (t • a))⁻¹ v) f
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [smul_neg,e.neg,inv_one,zero_add,zero_smul,e.zero,map_one,one_apply_eq_self,map_neg,
    LinearMap.neg_apply,e.line,mul_inv_rev,map_mul,mul_apply_eq_comp] using hh

theorem fixed_flow (a : L) {v : V} (hv : s.s a v = 0) (t : ℝ) :
    R.T (e.exp (t • a)) v = v := by
  apply (evalEquiv ℝ V).injective
  apply LinearMap.ext
  intro f
  change f (R.T (e.exp (t • a)) v) = f v
  have hd (u : ℝ) : HasDerivAt (fun r : ℝ => f (R.T (e.exp (r • a)) v)) 0 u := by
    have hh := R.der a v (f.comp (R.T (e.exp (u • a))))
    rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
    simpa only [LinearMap.comp_apply,zero_add,zero_smul,e.zero,map_one,one_apply_eq_self,
      hv,map_zero,e.line,map_mul,mul_apply_eq_comp] using hh
  simpa only [smul_zero,add_zero,zero_smul,e.zero,map_one,one_apply_eq_self] using
    primitive_constant hd t

end Parallel

end QINilpotent.PaperI.Mark
