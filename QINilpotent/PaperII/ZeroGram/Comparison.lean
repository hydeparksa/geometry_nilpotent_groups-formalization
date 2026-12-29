module

public import QINilpotent.PaperII.Opposite.Second

/-! Independence by comparison with the Gram matrix of the internal simple roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {v : ι → W} {β : ι → T →ₗ[ℝ] ℝ}

namespace Gram

theorem entry (diag : ∀ i, ⟪v i,v i⟫ = β i (sharp T (β i)))
    (off : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ -β i (sharp T (β j)))
    (c : ι → ℝ) (i j : ι) :
    |c i| * (|c j| * β i (sharp T (β j))) ≤ ⟪c i • v i,c j • v j⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← mul_assoc]
  by_cases n : i = j
  · subst j; rw [diag,abs_mul_abs_self]
  have k := mul_le_mul_of_nonneg_left (off i j n) (mul_nonneg (abs_nonneg (c i)) (abs_nonneg (c j)))
  have l := neg_abs_le (c i * c j * ⟪v i,v j⟫)
  rw [abs_mul,abs_mul] at l
  linarith

theorem independent [Fintype ι] (pos : ∀ i, 0 < β i Y)
    (diag : ∀ i, ⟪v i,v i⟫ = β i (sharp T (β i)))
    (off : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ -β i (sharp T (β j))) :
    LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e i
  by_contra n
  let f := ∑ j, |c j| • β j
  have g : f ≠ 0 := by
    have t : 0 < f Y := by
      simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (abs_nonneg _) (pos j).le)
        ⟨i,Finset.mem_univ _,mul_pos (abs_pos.mpr n) (pos i)⟩
    exact fun h => (by rw [h,LinearMap.zero_apply] at t; exact t.false)
  have k : f (sharp T f) ≤ ⟪∑ i, c i • v i,∑ i, c i • v i⟫ := by
    simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,map_smul,
      Finset.mul_sum,sum_inner,inner_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [real_inner_comm,sharp_symm]
      exact entry diag off c i j
  rw [e,inner_zero_left] at k
  exact (sharp_pos g).not_ge k

end Gram

end QINilpotent.PaperII.Higher
