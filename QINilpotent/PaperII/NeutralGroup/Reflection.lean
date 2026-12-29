module

public import QINilpotent.PaperII.NeutralGroup.Critical

/-! For the full skew algebra at most a single reflection
remains after maximisation. Two independent negative vectors
would provide a forbidden elementary rotation. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {P : Submodule ℝ (Module.End ℝ U)} {R S : Module.End ℝ U}
variable (f : Frame U)

def Frame.Reflects (R : Module.End ℝ U) (u : U) : Prop :=
  f.dot u u = 1 ∧ ∀ x, R x = x - (2 * f.dot u x) • u

theorem Frame.negative_unit (k : R * R = 1) (n : R ≠ 1) :
    ∃ u, f.dot u u = 1 ∧ R u = -u := by
  obtain ⟨x,h⟩ : ∃ x, R x ≠ x := by
    by_contra! h
    exact n (LinearMap.ext h)
  let v := R x - x
  have p := lt_of_le_of_ne (f.nonneg v) (fun e => h (sub_eq_zero.mp (f.definite e.symm)))
  have a : R v = -v := by
    unfold v
    rw [map_sub,← mul_apply_eq_comp,k,one_apply_eq_self,neg_sub]
  refine ⟨(Real.sqrt (f.dot v v))⁻¹ • v,?_,by rw [map_smul,a,smul_neg]⟩
  rw [map_smul (f.dot),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

variable {f}

theorem Frame.Critical.reflection (m : f.Critical R f.skew) (n : R ≠ 1) :
    ∃ u, f.Reflects R u := by
  have k := m.involution
  obtain ⟨u,h,g⟩ := f.negative_unit k n
  refine ⟨u,h,fun x => ?_⟩
  let v := x - R x
  have b : R v = -v := by
    unfold v
    rw [map_sub,← mul_apply_eq_comp,k,one_apply_eq_self,neg_sub]
  have e : f.plane u v * R = -f.plane u v := by
    apply LinearMap.ext
    intro w
    rw [mul_apply_eq_comp,LinearMap.neg_apply,f.plane_apply,f.plane_apply,
      ← m.iso.transpose k u,← m.iso.transpose k v,g,b,map_neg,LinearMap.neg_apply,
      map_neg,LinearMap.neg_apply,neg_smul,neg_smul,neg_sub_neg,neg_sub]
  have t := DFunLike.congr_fun (m.obstruction (f.plane_skew u v) e) u
  rw [f.plane_apply,h,one_smul,LinearMap.zero_apply,f.symm v] at t
  unfold v at t
  rw [map_sub,← m.iso.transpose k u,g,map_neg,LinearMap.neg_apply,
    sub_neg_eq_add,← two_mul,sub_eq_zero] at t
  linear_combination (norm := module) -t

end QINilpotent.PaperII.Rotations
