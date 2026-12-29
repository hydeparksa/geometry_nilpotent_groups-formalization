module

public import QINilpotent.PaperI.CutTests.Separate

/-! The weak closedness identity and the ordinary scalar form seen by a smooth test vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Scalar
variable [FiniteDimensional ℝ L] {α : L →ₗ[ℝ] E}

def Closed (S : Action G E) (e : ExpChart G L) (α : L →ₗ[ℝ] E) : Prop :=
  ∀ a b u, S.Smooth e u →
    ⟪α a,S.D e b u⟫ - ⟪α b,S.D e a u⟫ = ⟪α (e.ad a b),u⟫

noncomputable def form (S : Action G E) (α : L →ₗ[ℝ] E) (u : E) (g : G) : L →L[ℝ] ℝ :=
  (innerSL ℝ (S.T g⁻¹ u)).comp α.toContinuousLinearMap

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem evaluate (u : E) (g : G) (a : L) :
    form S α u g a = ⟪α a,S.T g⁻¹ u⟫ := real_inner_comm _ _

omit [IsTopologicalGroup G] in
theorem smooth_test {u : E} (hu : S.Smooth e u) : smooth e (form S α u) := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  simp only [Function.comp_apply,evaluate,← e.neg]
  exact ContDiff.inner ℝ contDiff_const
    ((show ContDiff ℝ ∞ _ from hu).comp contDiff_id.neg)

omit [IsTopologicalGroup G] in
theorem field_test (law : smoothLaw e) {u : E} (hu : S.Smooth e u) (g : G) (a b : L) :
    field e a (fun z => form S α u z b) g = -⟪α b,S.D e a (S.T g⁻¹ u)⟫ := by
  have hh : smooth e (fun z => form S α u z b) :=
    ContDiff.clm_apply (smooth_test hu) contDiff_const
  apply (field_zero law hh g a).unique
  simp only [evaluate,mul_inv_rev,S.mul]
  simpa only [inner_neg_right,inner_zero_left,add_zero] using
    (hasDerivAt_const (0:ℝ) (α b)).inner ℝ ((hu.shift law g⁻¹).inverse law a)

theorem frame_closed (law : smoothLaw e) (h : Closed S e α) {u : E} (hu : S.Smooth e u) :
    FrameClosed e (form S α u) := by
  intro g a b
  rw [field_test law hu,field_test law hu,evaluate,neg_sub_neg]
  exact h _ _ _ (hu.shift law _)

end Scalar

end QINilpotent.PaperI.Cuts
