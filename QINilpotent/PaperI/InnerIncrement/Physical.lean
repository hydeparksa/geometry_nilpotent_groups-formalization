module

public import QINilpotent.PaperI.InnerIncrement.Reversed

/-! Physical differentiation of the reversed increment, with the contragredient sign on rows. -/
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
    (hc : ∀ a v, α a v ∈ (Space.fixed S ⊤).Wᗮ)
    {P : ℕ → Space S} (hP : Common e P)
    {p : ℕ → V →ₗ[ℝ] E} (hp : ∀ j v, s.Solves (P j) α (p j) v)

noncomputable def forward (α : L →ₗ[ℝ] V →ₗ[ℝ] E) (g : G) : V →ₗ[ℝ] E where
  toFun := R.c α S g
  map_add' v w := by
    have hh := intervalIntegral.integral_add
      ((R.cont_along hS α (e.exp.symm g) v).intervalIntegrable 0 1 (μ := volume))
      ((R.cont_along hS α (e.exp.symm g) w).intervalIntegrable 0 1)
    simpa only [c,along,map_add] using hh
  map_smul' t v := by
    simp only [c,along,map_smul,intervalIntegral.integral_smul,RingHom.id_apply]

noncomputable def reverse (α : L →ₗ[ℝ] V →ₗ[ℝ] E) (g : G) : V →ₗ[ℝ] E :=
  (R.forward hS α g).comp (R.T g)

include hS

theorem reverse_derivative (x : L) (v : V) :
    HasDerivAt (fun t : ℝ => R.m α S (e.exp (t • x)) v) (α x v) 0 := by
  let T (t : ℝ) := R.forward hS α (e.exp (t • x))
  have hh := differentiate (T := T) (d := α x) (t := 0)
    (fun w => R.derivative hS α x w) (w := fun t => R.T (e.exp (t • x)) v) (R.der x v)
  change HasDerivAt _ (α x (R.T (e.exp ((0:ℝ) • x)) v) +
    R.c α S (e.exp ((0:ℝ) • x)) (s.s x v)) _ at hh
  rw [zero_smul,e.zero,map_one,one_apply_eq_self,R.zero,add_zero] at hh
  exact hh

include hc hP hp in
theorem physical (g : G) (x : L) (v : V) :
    HasDerivAt (fun t : ℝ => R.m α S (g * e.exp (t • x)) v)
      (S.T g (α x v) + R.m α S g (s.s x v)) 0 := by
  have hh := differentiate (T := fun _ => R.reverse hS α g) (d := 0) (t := 0)
    (fun w => hasDerivAt_const _ _) (w := fun t => R.T (e.exp (t • x)) v) (R.der x v)
  rw [LinearMap.zero_apply,zero_add] at hh
  have hk := (S.T g).hasFDerivAt.comp_hasDerivAt 0 (R.reverse_derivative (α := α) hS x v)
  simp_rw [R.reversed hS hc hP hp]
  rw [add_comm]
  exact hh.fun_add hk

end Parallel

end QINilpotent.PaperI.Mark
