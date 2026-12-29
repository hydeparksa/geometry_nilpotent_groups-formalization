module

public import QINilpotent.PaperII.NeutralGroup.Isometry

/-! At a maximum of the sum of column pairings the residual
orthogonal map is symmetric if its skew part is available.
No available non-zero skew map can be supported on the
negative eigenspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {P : Submodule ℝ (Module.End ℝ U)} {R S : Module.End ℝ U}
variable (f : Frame U)

structure Frame.Critical (R : Module.End ℝ U) (P : Submodule ℝ (Module.End ℝ U)) : Prop where
  iso : f.Orthogonal R
  first : ∀ A ∈ P, ∑ i, f.dot (R (f.e i)) (A (f.e i)) = 0
  second : ∀ A ∈ P, 0 ≤ ∑ i, f.dot (A (R (f.e i))) (A (f.e i))

theorem Frame.zero_norm (h : ∑ i, f.dot (A (f.e i)) (A (f.e i)) = 0) : A = 0 := by
  have t := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => f.nonneg _).mp h
  have e (i) := f.definite (t i (Finset.mem_univ _))
  apply LinearMap.ext
  intro u
  rw [← f.total u,map_sum]
  simp only [map_smul,e,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

variable {f}

theorem Frame.Critical.symmetric (m : f.Critical R P) (o : f.Orthogonal S)
    (a : R - S ∈ P) : R = S := by
  apply sub_eq_zero.mp
  apply f.zero_norm
  rw [← mul_zero (2:ℝ)]
  conv_rhs => rw [← m.first _ a,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.sub_apply,map_sub (f.dot),LinearMap.sub_apply,map_sub,map_sub,
    m.iso _ _,o _ _,f.symm (S _)]
  ring

theorem Frame.Critical.obstruction (m : f.Critical R P) (a : A ∈ P)
    (k : A * R = -A) : A = 0 := by
  have h := m.second A a
  simp only [← mul_apply_eq_comp,k,LinearMap.neg_apply,map_neg (f.dot),
    LinearMap.neg_apply,Finset.sum_neg_distrib,neg_nonneg] at h
  exact f.zero_norm (le_antisymm h (Finset.sum_nonneg fun _ _ => f.nonneg _))

theorem Frame.Critical.involution (m : f.Critical R f.skew) : R * R = 1 := by
  obtain ⟨S,o,e,_⟩ := m.iso.inverse
  exact (m.symmetric o (m.iso.skew e)).symm ▸ e

end QINilpotent.PaperII.Rotations
