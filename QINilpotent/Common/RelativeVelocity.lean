module

public import QINilpotent.Common.InverseDexp

/-! The velocity of the displacement between two curves. This is the
contact equation before specialising the two velocities to horizontal
directions. Both curves need only have a velocity at the chosen time. -/
@[expose] public section
namespace QINilpotent.ExpChart
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product)
    {f g : ℝ → G} {X Y : L} {t : ℝ}

def leftVelocity (e : ExpChart G L) (f : ℝ → G) (X : L) (t : ℝ) : Prop :=
  HasDerivAt (fun s => e.exp.symm ((f t)⁻¹ * f s)) X t

omit [IsTopologicalGroup G] in
theorem leftVelocity.translate (a : G) (h : e.leftVelocity f X t) :
    e.leftVelocity (fun s => a * f s) X t := by
  simpa only [leftVelocity,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using! h

omit [IsTopologicalGroup G] in
include law in
theorem leftVelocity.log (h : e.leftVelocity f X t) :
    HasDerivAt (fun s => e.exp.symm (f s)) (e.psi (e.exp.symm (f t)) X) t := by
  have eq : e.exp.symm ((f t)⁻¹ * f t) = 0 := by
    rw [inv_mul_cancel,← e.zero,e.exp.symm_apply_apply]
  have d : HasFDerivAt (fun y => e.product (e.exp.symm (f t),y))
      (e.psi (e.exp.symm (f t))) (e.exp.symm ((f t)⁻¹ * f t)) := by
    rw [eq]
    exact left_at_zero law _
  simpa only [Function.comp_def,product,e.exp.apply_symm_apply,mul_inv_cancel_left] using!
    d.comp_hasDerivAt t h

include law in
theorem relative_velocity (hf : e.leftVelocity f X t) (hg : e.leftVelocity g Y t) :
    let k := e.exp.symm ((f t)⁻¹ * g t)
    HasDerivAt (fun s => e.exp.symm ((f s)⁻¹ * g s)) (e.ad k X + e.psi k (Y-X)) t := by
  let k := e.exp.symm ((f t)⁻¹ * g t)
  let a := fun s => e.exp.symm ((f t)⁻¹ * f s)
  let b := fun s => e.exp.symm ((g t)⁻¹ * g s)
  let r := fun s => (f s)⁻¹ * g s
  let A := e.Ad (e.exp (-k))
  have da : HasDerivAt (fun s => A (-a s)) (A (-X)) t :=
    A.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.neg hf)
  have va : A (-a t) = 0 := by simp [a,← e.zero]
  have vb : b t = 0 := by simp [b,← e.zero]
  have der : e.leftVelocity r (A (-X)+Y) t := by
    have d := e.product_deriv da (show HasDerivAt b Y t from hg) va vb
    have eq (s : ℝ) : e.product (A (-a s),b s) = e.exp.symm ((r t)⁻¹ * r s) := by
      apply e.exp.injective
      simp only [product,e.exp.apply_symm_apply,A,exp_Ad,e.neg,a,b,k,r]
      group
    simp only [eq] at d
    exact d
  have id : e.psi k (A (-X)+Y) = e.ad k X + e.psi k (Y-X) := by
    have add : A (-X)+Y = e.dexp k (e.ad k X) + (Y-X) := by
      rw [map_neg,eq_sub_of_add_eq (dexp_ad law k X)]
      dsimp only [A]
      abel
    rw [add,map_add,psi_dexp law]
  change HasDerivAt _ (e.ad k X + e.psi k (Y-X)) t
  rw [← id]
  exact der.log law

end QINilpotent.ExpChart
