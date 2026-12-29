module

public import QINilpotent.PaperII.Rotations.Identification

/-! Paper II §12, mult:rotation. Elementary facts about
isometries of the parameter spaces with the chosen metrics. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}

variable (f : Frame U)

theorem Frame.nonneg (u : U) : 0 ≤ f.dot u u := by
  conv_rhs => arg 2; rw [← f.total u]
  rw [map_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [map_smul,smul_eq_mul,f.symm]
    exact mul_self_nonneg _

theorem Frame.definite (h : f.dot u u = 0) : u = 0 := by
  have t : ∑ i, f.dot (f.e i) u * f.dot (f.e i) u = 0 := by
    conv_rhs => rw [← h]
    conv_rhs => arg 2; rw [← f.total u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,f.symm]
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp t
  rw [← f.total u]
  exact Finset.sum_eq_zero fun i _ => by
    rw [mul_self_eq_zero.mp (z i (Finset.mem_univ _)),zero_smul]

def Frame.Orthogonal (A : Module.End ℝ U) : Prop := ∀ u v, f.dot (A u) (A v) = f.dot u v

variable {f}

theorem Frame.Orthogonal.mul (a : f.Orthogonal A) (b : f.Orthogonal B) :
    f.Orthogonal (A * B) := fun x y => (a (B x) (B y)).trans (b x y)

theorem Frame.Orthogonal.inverse (a : f.Orthogonal A) :
    ∃ B, f.Orthogonal B ∧ A * B = 1 ∧ B * A = 1 := by
  have i : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    apply f.definite
    rw [← a x x,h,map_zero]
  let e := LinearEquiv.ofBijective A ⟨i,LinearMap.injective_iff_surjective.mp i⟩
  refine ⟨e.symm.toLinearMap,?_,LinearMap.ext e.apply_symm_apply,
    LinearMap.ext e.symm_apply_apply⟩
  intro x y
  exact (a (e.symm x) (e.symm y)).symm.trans (by
    change f.dot (e (e.symm x)) (e (e.symm y)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply])

theorem Frame.Orthogonal.transpose (a : f.Orthogonal A) (e : A * B = 1) (x y : U) :
    f.dot (A x) y = f.dot x (B y) := by
  have t := a x (B y)
  rw [← mul_apply_eq_comp,e,one_apply_eq_self] at t
  exact t

theorem Frame.Orthogonal.skew (a : f.Orthogonal A) (e : A * B = 1) : A - B ∈ f.skew := by
  intro x y
  rw [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,
    a.transpose e,f.symm (B x),← a.transpose e y x,f.symm (A y),neg_sub]

end QINilpotent.PaperII.Rotations
