module

public import QINilpotent.PaperII.LocalWeights.Countable

/-! Exterior multiplication recovers the cofactor pairing even for
distinct source and target spaces. This supplies compactly supported
Lipschitz tests for closed pullbacks. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalWeights
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {h : E → W} {k : ℝ≥0} {x : E} {y : W} {r R : ℝ} {a b χ : E → ℝ} {φ ψ : W → ℝ}
variable {η : ContDiffBump x} {C : ℝ}
variable {d : ℕ} {u : Basis (Fin (d+1)) ℝ W} {v : Basis (Fin (d+1)) ℝ E}
    {α : Form W d} {L : E →L[ℝ] W}

noncomputable def column (v : Basis (Fin (d+1)) ℝ E) (α : Form W d) (L : E →L[ℝ] W) :=
  contract (simple v) (α.compContinuousLinearMap L)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ W] in
theorem column_eq (v : Basis (Fin (d+1)) ℝ E) (α : Form W d) (L : E →L[ℝ] W) (ξ : E →L[ℝ] ℝ) :
    ξ (column v α L) = wedge ξ (α.compContinuousLinearMap L) v := by
  rw [column,contract_eq,simple_apply]

omit [MeasurableSpace E] [BorelSpace E] in
theorem column_law (v : Basis (Fin (d+1)) ℝ E) (u : Basis (Fin (d+1)) ℝ W)
    (L : E →L[ℝ] W) (w : W) :
    L (column v (Forms.interior u w) L) = volumeForm u (L ∘ v) • w := by
  apply form_sep
  intro ξ
  have e : contract (simple u) (Forms.interior u w) = w := by
    have q := cofactor_mul u (ContinuousLinearMap.id ℝ W) w
    have d : (ContinuousLinearMap.id ℝ W).det = 1 := LinearMap.det_id
    rw [d,one_smul] at q
    exact q
  have z : wedge ξ (Forms.interior u w) = ξ w • volumeForm u := by
    rw [top_eq u (wedge _ _),← simple_apply,← contract_eq,e]
  change ξ.comp L (column v _ L) = _
  rw [column_eq,show wedge (ξ.comp L) ((Forms.interior u w).compContinuousLinearMap L) v =
    wedge ξ (Forms.interior u w) (L ∘ v) by rw [wedge_apply,wedge_apply]; rfl]
  rw [z,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem column_field (p : LipschitzWith k h) (v : Basis (Fin (d+1)) ℝ E) (α : Form W d) :
    Leaf.Field (fun z => column v α (fderiv ℝ h z)) := by
  have c : ContDiff ℝ ∞ (column v α) := by
    apply smooth_vector
    intro ξ
    simp_rw [column_eq]
    let T := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := d)).comp
      (StrongDual.smulRightL ℝ E (Form E d) ξ)
    apply (simple v).contDiff.comp
    apply T.contDiff.comp
    apply smooth_of_eval
    intro y
    exact α.toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const)
  obtain ⟨B,r⟩ := (isCompact_closedBall (0 : E →L[ℝ] W) k).exists_bound_of_continuousOn
    c.continuous.continuousOn
  exact ⟨c.continuous.measurable.comp (measurable_fderiv ℝ h),B,fun x =>
    r _ (by rw [mem_closedBall,dist_zero_right]; exact norm_fderiv_le_of_lipschitz ℝ p)⟩

omit [BorelSpace E] [IsAddHaarMeasure μ] [FiniteDimensional ℝ W] in
theorem column_free (m : weakClosed μ
    (fun z => a z • α.compContinuousLinearMap (fderiv ℝ h z))) (v : Basis (Fin (d+1)) ℝ E) :
    DivFree μ a (fun z => column v α (fderiv ℝ h z)) := by
  intro χ q c
  simpa only [column_eq,wedge_smul_right,_root_.smul_apply,smul_eq_mul]
    using m χ q c v

end QINilpotent.PaperII.LocalWeights
