module

public import QINilpotent.PaperII.LocalDegree.Similarity

/-! The same similarity factor occurs on both sides of the
pushforward identity. Its value depends only on the dilation. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalDegree
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Degree Crossing

variable {G : Type*} [MetricSpace G]
    {F : G → G} {x y : G} {s U W K A B : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} {r p b : G → ℝ} {a d M : ℝ}
variable [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ] [LocallyCompactSpace G]
    [SecondCountableTopology G] {D : Dilations G} {t : ℝ}

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsHaarMeasure μ] in
theorem test (h : Constant μ F r U W a) (l : Continuous F)
    (o : IsOpen U) (k : IsCompact K) (s : K ⊆ W)
    (m : Measurable b) (v : ∃ M, ∀ y, ‖b y‖ ≤ M) (z : ∀ y ∉ K, b y = 0) :
    (∫ x, b (F x) * U.indicator r x ∂μ) = a * ∫ y, b y ∂μ := by
  obtain ⟨M,p⟩ := v
  have n : ∀ x ∉ F ⁻¹' K, b (F x) * r x = 0 :=
    fun x g => by rw [z (F x) g,zero_mul]
  have eq := h k s m ⟨M,fun y _ => p y⟩
  rw [← restrict_restrict (k.measurableSet.preimage l.measurable),
    setIntegral_eq_integral_of_forall_compl_eq_zero n,
    setIntegral_eq_integral_of_forall_compl_eq_zero z,
    ← integral_indicator o.measurableSet] at eq
  simpa only [indicator_mul_right] using eq

theorem scalar (μ : Measure G) [IsHaarMeasure μ] (p : 0 < t) (D : Dilations G) :
    ∃ C : ℝ, ∀ (x : G) (f : G → ℝ),
      (∫ y, f (x * D.δ t y) ∂μ) = C * ∫ y, f y ∂μ := by
  have : IsHaarMeasure (μ.map (D.δ t)) := (D.δ t).isHaarMeasure_map μ
    (D.continuous p) (D.symm_continuous p)
  let α := haarScalarFactor (μ.map (D.δ t)) μ
  have e : μ.map (D.δ t) = (α : ENNReal) • μ := isMulLeftInvariant_eq_smul _ _
  let T : G ≃ₜ G := ⟨(D.δ t).toEquiv,D.continuous p,D.symm_continuous p⟩
  have m : MeasurableEmbedding (D.δ t) := T.measurableEmbedding
  refine ⟨(α : ℝ),fun x f => ?_⟩
  rw [← m.integral_map (fun y => f (x*y)),e,integral_smul_measure,integral_mul_left_eq_self]
  rfl

theorem scale_test (h : Constant μ F r U W a) (l : Continuous F)
    (o : IsOpen U) (x : G) (p : 0 < t) (b : G → ℝ)
    (u : Continuous b) (k : HasCompactSupport b)
    (s : (fun y => F x * D.δ t y) '' tsupport b ⊆ W) :
    (∫ y, b (PaperII.rescale D F x t y) * U.indicator r (x * D.δ t y) ∂μ) =
      a * ∫ y, b y ∂μ := by
  let g (y : G) := b ((D.δ t).symm ((F x)⁻¹*y))
  have c : Continuous g := u.comp ((D.symm_continuous p).comp
    (continuous_const.mul continuous_id))
  obtain ⟨M,j⟩ := u.bounded_above_of_compact_support k
  have z := test h l o (k.isCompact.image (continuous_const.mul (D.continuous p))) s
    c.measurable ⟨M,fun _ => j _⟩ (fun y n => by
      change b ((D.δ t).symm ((F x)⁻¹*y)) = 0
      exact image_eq_zero_of_notMem_tsupport (show (D.δ t).symm ((F x)⁻¹*y) ∉ tsupport b from
        fun m => n ⟨_,m,by simp⟩))
  obtain ⟨C,q⟩ := scalar μ p D
  have e : (∫ y, b y ∂μ) = C * ∫ y, g y ∂μ := by
    simpa only [g,inv_mul_cancel_left,MulEquiv.symm_apply_apply] using q (F x) g
  refine (q x (fun y => g (F y) * U.indicator r y)).trans ?_
  rw [z,e,mul_left_comm]

end QINilpotent.PaperII.LocalDegree
