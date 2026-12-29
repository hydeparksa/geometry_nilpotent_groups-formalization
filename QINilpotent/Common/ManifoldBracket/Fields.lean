module

public import QINilpotent.Common.InverseDexp
public import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! The left invariant field of a vector v in exponential coordinates. Its odd part is half the adjoint action. This gives the Lie bracket at the origin without using any structure theory of Lie groups. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Module Filter Topology VectorField
open scoped ContDiff Manifold

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product)

noncomputable def invariant (e : ExpChart G L) (v x : L) : L := e.psi x v

include law

theorem odd_psi (x y : L) : e.psi x y - e.psi (-x) y = e.ad x y := by
  let v := e.Ad (e.exp (-x)) y
  have eq (z : L) : e.product (x,e.Ad (e.exp (-x)) z) = -e.product (-x,-z) := by
    apply e.exp.injective
    simp only [product,e.exp.apply_symm_apply,e.exp_Ad,e.neg,mul_inv_rev,inv_inv]
    group
  have a := (left_at_zero law x)
  have f : HasFDerivAt (fun z => e.product (x,e.Ad (e.exp (-x)) z))
      ((e.psi x).comp (e.Ad (e.exp (-x)))) 0 := by
    refine HasFDerivAt.comp 0 (g := fun w => e.product (x,w)) (f := e.Ad (e.exp (-x))) (g' := e.psi x) ?_ (e.Ad _).hasFDerivAt
    · rw [map_zero]; exact a
  have g : HasFDerivAt (fun z => -e.product (-x,-z))
      (-((e.psi (-x)).comp (-ContinuousLinearMap.id ℝ L))) 0 := by
    apply HasFDerivAt.neg
    refine HasFDerivAt.comp 0 (g := fun w => e.product (-x,w)) (f := fun z => -z) (g' := e.psi (-x)) ?_ (hasFDerivAt_id _).neg
    · rw [neg_zero]; exact left_at_zero law _
  have d : e.psi x v = e.psi (-x) y := by
    simp_rw [eq] at f
    simpa [v] using congrArg (fun A : L →L[ℝ] L => A y) (f.unique g)
  rw [← d,← map_sub,show y - v = e.dexp x (e.ad x y) from
    (eq_sub_of_add_eq (dexp_ad law x y)).symm,psi_dexp law]

omit [IsTopologicalGroup G] in
theorem invariant_zero (v : L) : e.invariant v 0 = v := by
  simpa only [invariant,e.dexp_zero,ContinuousLinearMap.id_apply] using psi_dexp law 0 v

omit [IsTopologicalGroup G] in
theorem invariant_smooth (v : L) : ContDiff ℝ ∞ (e.invariant v) :=
  (smooth_psi law).clm_apply contDiff_const

end QINilpotent.ExpChart
