module

public import QINilpotent.PaperII.WallVolume.Dichotomy

/-! An orthogonal change of basis leaves the diagonal sum of any bilinear map unchanged. -/
@[expose] public section
namespace QINilpotent.PaperII.WallClass
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume

variable {U E : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup E] [Module ℝ E] {A : Module.End ℝ U} {f : Rotations.Frame U}

theorem transformed (h : f.Orthogonal A) (v : U) :
    ∑ i, f.dot (A (f.e i)) v • A (f.e i) = v := by
  obtain ⟨B,_,eq,_⟩ := h.inverse
  have t := congrArg A (f.total (B v))
  rw [map_sum,← mul_apply_eq_comp,eq,one_apply_eq_self] at t
  simpa only [h.transpose eq,map_smul] using t

theorem contraction (h : f.Orthogonal A) (F : U →ₗ[ℝ] U →ₗ[ℝ] E) :
    ∑ i, F (A (f.e i)) (A (f.e i)) = ∑ i, F (f.e i) (f.e i) := by
  calc
    _ = ∑ i, ∑ j, f.dot (f.e j) (A (f.e i)) • F (f.e j) (A (f.e i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => arg 1; arg 2; rw [← f.total (A (f.e i))]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have t := congrArg (F (f.e j)) (transformed h (f.e j))
      rw [map_sum] at t
      simp only [f.symm (f.e j)]
      simpa only [map_smul] using t

end QINilpotent.PaperII.WallClass
