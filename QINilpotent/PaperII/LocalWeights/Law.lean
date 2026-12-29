module

public import QINilpotent.PaperII.LocalWeights.Cofactors

/-! Test the closed pullbacks against a function of the target.
The transition region of the source cutoff cannot meet the test
support. This gives the local law for the signed determinant. -/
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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ W] [NormedSpace ℝ W] in
theorem cutoff (u : Lower η h C) (c : 0 < C) (r : C*(2*R) < η.rIn)
    (t : tsupport φ ⊆ closedBall (h x) (2*R)) (z : E) :
    φ (h z) • fderiv ℝ η z = 0 := by
  by_cases m : φ (h z) = 0
  · rw [m,zero_smul]
  by_cases y : z ∈ tsupport η
  · have l : dist z x < η.rIn := (u z y).trans_lt
      ((mul_le_mul_of_nonneg_left (mem_closedBall.mp (t (subset_tsupport _ m))) c.le).trans_lt r)
    have e : (η : E → ℝ) =ᶠ[𝓝 z] (fun _ => 1) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr l)]
        with w hw using η.one_of_mem_closedBall (ball_subset_closedBall hw)
    rw [e.fderiv_eq,fderiv_const_apply,smul_zero]
  rw [fderiv_of_notMem_tsupport ℝ y,smul_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ W] in
theorem compact (p : LipschitzWith k h) (s : ContDiff ℝ ∞ φ) (η : ContDiffBump x) :
    ∃ K, LipschitzWith K (localise η h φ) := by
  have t : ContDiff ℝ 1 (fun z : E × W => η z.1 * φ z.2) :=
    (η.contDiff.comp contDiff_fst).mul ((s.of_le (by simp)).comp contDiff_snd)
  apply compact_lip _ (η.hasCompactSupport.mul_right)
  exact t.locallyLipschitz.comp (LipschitzWith.id.prodMk p).locallyLipschitz

theorem law (p : LipschitzWith k h) (b : Bounded a)
    (v : Basis (Fin (d+1)) ℝ E) (u : Basis (Fin (d+1)) ℝ W)
    (t : ∀ α : Form W d, weakClosed μ
      (fun z => a z • α.compContinuousLinearMap (fderiv ℝ h z))) :
    Law μ h (fun z => a z * minor h (volumeForm u) v z) := by
  intro x η C R c q r φ s m w
  obtain ⟨K,e⟩ := compact p s η
  have l := (column_free (t (Forms.interior u w)) v).lipschitz b
    (column_field p _ _) e η.hasCompactSupport.mul_right
  refine Eq.trans (integral_congr_ae ?_) l
  filter_upwards [p.ae_differentiableAt] with z j
  have y := s.differentiable (by simp) (h z)
  have f : fderiv ℝ (localise η h φ) z = η z • (fderiv ℝ φ (h z)).comp (fderiv ℝ h z) := by
    change fderiv ℝ ((η : E → ℝ) * (φ ∘ h)) z = _
    rw [fderiv_mul ((show ContDiff ℝ 1 η from η.contDiff).differentiable (by simp) _) (y.comp z j),
      Function.comp_apply,cutoff q c r m,add_zero,fderiv_comp _ y j]
  rw [f,_root_.smul_apply,ContinuousLinearMap.comp_apply,column_law,map_smul]
  simp only [smul_eq_mul,localise,minor]
  ring

end QINilpotent.PaperII.LocalWeights
