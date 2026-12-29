module

public import QINilpotent.PaperI.InnerIncrement.Segment

/-! The derivative of the moving primitive contains two opposite copies of the twist. -/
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
variable [CompleteSpace E] {α : L →ₗ[ℝ] V →ₗ[ℝ] E} (hS : S.Strong)
    {M : Space S} {p : V →ₗ[ℝ] E} (hp : ∀ v, s.Solves M α p v)

include hp

theorem primitive_deriv (x : L) (v : V) (t : ℝ) :
    HasDerivAt (fun r : ℝ => S.T (e.exp (r • x)) (p (R.T (e.exp (r • x))⁻¹ v)))
      (M.P (R.along α S x v t)) t := by
  let T (r : ℝ) := (S.T (e.exp (r • x))).toLinearMap.comp p
  let d := (S.T (e.exp (t • x))).toLinearMap.comp
    (M.P.toLinearMap.comp (α x) + p.comp (s.s x))
  have der (w : V) : HasDerivAt (fun r => T r w) (d w) t := ((hp w).2 x).line t
  have hh := differentiate (T := T) (d := d) der (w := fun r => R.T (e.exp (r • x))⁻¹ v)
    (R.backward x v t)
  simp only [d,T,LinearMap.comp_apply,LinearMap.add_apply,ContinuousLinearMap.coe_coe,
    map_add,map_neg,add_neg_cancel_right] at hh
  rw [along,M.comm]
  exact hh

include hS

theorem primitive (g : G) (v : V) : M.P (R.c α S g v) = S.T g (p (R.T g⁻¹ v)) - p v := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  have hc := R.cont_along hS α x v
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => R.primitive_deriv hp x v t)
    ((M.P.continuous.comp hc).intervalIntegrable 0 1)
  rw [M.P.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),one_smul,zero_smul,
    e.zero,S.one,inv_one,map_one,one_apply_eq_self] at hh
  rw [c,e.exp.symm_apply_apply]
  exact hh

theorem reverse_primitive (g : G) (v : V) :
    M.P (R.m α S g v) = S.T g (p v) - p (R.T g v) := by
  rw [m,R.primitive hS hp,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

end Parallel

end QINilpotent.PaperI.Mark
