module

public import QINilpotent.PaperI.ThresholdFlag.Basic

/-! Integrating a flow gives bounded operators. Their symmetrised average is self-adjoint. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
namespace Frequency
variable {x y : E} {r t : ℝ} {M : Space S}

omit [CompleteSpace E] in
theorem inc_norm (Y : L) (x : E) (t : ℝ) :
    ‖inc e S Y x t‖ ≤ |t| * ‖x‖ := by
  rw [inc,mul_comm]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s => S.T (e.exp (s • Y)) x)
    (fun s _ => (S.norm _ _).le)

noncomputable def orbit (hS : S.Strong) (e : ExpChart G L) (Y : L) (t : ℝ) : E →L[ℝ] E :=
  LinearMap.mkContinuous {
    toFun x := inc e S Y x t
    map_add' x y := by
      unfold inc
      simp only [map_add]
      exact intervalIntegral.integral_add ((line_cont hS e Y x).intervalIntegrable _ _)
        ((line_cont hS e Y y).intervalIntegrable _ _)
    map_smul' c x := by
      simp only [inc,map_smul,intervalIntegral.integral_smul,RingHom.id_apply] }
    |t| (fun x => inc_norm _ x _)

noncomputable def mean (hS : S.Strong) (e : ExpChart G L) (Y : L) (r : ℝ) : E →L[ℝ] E :=
  (2*r)⁻¹ • (orbit hS e Y r - orbit hS e Y (-r))

omit [CompleteSpace E] in
theorem mean_apply : mean hS e Y r x =
    (2*r)⁻¹ • (inc e S Y x r - inc e S Y x (-r)) := rfl

omit [CompleteSpace E] in
theorem mean_bound (hr : 0 < r) : ‖mean hS e Y r x‖ ≤ ‖x‖ := by
  rw [mean_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ((add_le_add (inc_norm Y x r) (inc_norm Y x (-r))).trans ?_)
  rw [abs_neg,abs_of_pos hr]
  exact le_of_eq (by ring)

theorem mean_comm (M : Space S) : mean hS e Y r (M.P x) = M.P (mean hS e Y r x) := by
  rw [mean_apply,mean_apply,projected hS,projected hS,map_smul,map_sub]

include hS

theorem adjoint (x y : E) (t : ℝ) : ⟪x,inc e S Y y t⟫ = -⟪inc e S Y x (-t),y⟫ := by
  let f := fun t : ℝ => ⟪y,S.T (e.exp (t • Y)) x⟫
  rw [real_inner_comm y (inc _ _ _ _ _)]
  change innerSL ℝ x (inc e S Y y t) = -innerSL ℝ y (inc e S Y x (-t))
  rw [inc,inc,← (innerSL ℝ x).intervalIntegral_comp_comm
    ((line_cont hS e Y y).intervalIntegrable _ _),
    ← (innerSL ℝ y).intervalIntegral_comp_comm ((line_cont hS e Y x).intervalIntegrable _ _)]
  have eq (s : ℝ) : innerSL ℝ x (S.T (e.exp (s • Y)) y) = f (-s) := by
    change ⟪x,S.T (e.exp (s • Y)) y⟫ = _
    rw [S.adj,real_inner_comm]
    simp only [f,neg_smul,e.neg]
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]
  rfl

theorem symmetric (x y : E) : ⟪x,mean hS e Y r y⟫ = ⟪mean hS e Y r x,y⟫ := by
  rw [mean_apply,mean_apply,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,adjoint hS,adjoint hS,neg_neg]
  ring

end Frequency

end Threshold

end QINilpotent.PaperI
