module

public import QINilpotent.PaperI.SmoothWord.Polynomial

/-! The column map is the identity at zero. Its invertibility neighbourhood is independent of scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace Frame
variable {n : ℕ} (F : Frame e n)

noncomputable def mat (z : Params n) : Params n →L[ℝ] Params n :=
  ∑ i, StrongDual.smulRightL ℝ (Params n) (Params n) (ContinuousLinearMap.proj i)
    (F.project (F.column i z))

theorem mat_apply (z a : Params n) : F.mat z a = ∑ i, a i • F.project (F.column i z) := by
  unfold mat
  rw [sum_apply]
  rfl

theorem mat_zero : F.mat 0 = ContinuousLinearMap.id ℝ (Params n) := by
  ext a j
  rw [mat_apply]
  simp [F.column_zero,F.basis,unit,Pi.single_apply,Finset.sum_apply]

include C in
theorem mat_smooth : ContDiff ℝ ∞ F.mat := by
  unfold mat
  refine ContDiff.sum fun i _ => ?_
  exact (StrongDual.smulRightL ℝ (Params n) (Params n)
    (ContinuousLinearMap.proj i)).contDiff.comp (F.column_smooth C i)

include C in
theorem invertible : {z | (F.mat z).IsInvertible} ∈ 𝓝 0 := by
  apply (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (F.mat_smooth C).continuous).mem_nhds
  change (F.mat 0).IsInvertible
  rw [mat_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ (Params n),rfl⟩

noncomputable def recover (r : ℝ) : Params n →ₗ[ℝ] L where
  toFun a := ∑ i, a i • F.v i r
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,smul_smul]

theorem recover_mat (z a : Params n) (r : ℝ) :
    F.recover r (F.mat z a) = ∑ i, a i • F.column i z r := by
  rw [mat_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,show F.recover r (F.project (F.column i z)) = F.column i z r from
      F.expand _ (F.column_axis i z) r]

end Frame

end QINilpotent.PaperI.Window
