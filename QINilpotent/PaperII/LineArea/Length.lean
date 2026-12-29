module

public import QINilpotent.PaperII.LineArea.Inverse

/-! Length in the level variable, with multiplicity one on an
injective sheet. A critical sheet has zero length on every line
by the upper bound in one-dimensional change of variables. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing.Sheet
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] {μ : Measure G}
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}
variable (q : Sheet H F f v K) (w : G)

theorem time_measurable [IsIsometricSMul G G] (u : Continuous F) :
    MeasurableSet (q.times w) := by
  obtain ⟨_,l⟩ := path_lip H.horizontal w v
  exact ((q.compact.image u).isClosed.preimage l.continuous).measurableSet

theorem critical (n : q.orientation = 0) (p : t ∈ q.times w) :
    q.d (path H.horizontal w v t) = 0 := by
  rw [← q.delivered w p,q.agrees _ (q.on_sheet w p)]
  exact sign_zero.mp ((q.sign_eq _ (q.on_sheet w p)).trans n)

theorem width [IsIsometricSMul G G] (u : Continuous F) :
    volume {t | (w,t) ∈ tube H.horizontal v F f K} =
      ∫⁻ s in q.times w, ENNReal.ofReal |q.d (path H.horizontal w v s)| := by
  rw [q.levels w]
  have m := q.time_measurable w u
  by_cases n : q.orientation = 0
  · have a (s) (p : s ∈ q.times w) : HasDerivWithinAt (f ∘ q.branch w) 0 (q.times w) s :=
      q.critical w n p ▸ q.derivative w s p
    have z := addHaar_image_le_lintegral_abs_det_fderiv volume m
      (fun x hx => (a x hx).hasFDerivWithinAt)
    simp only [ContinuousLinearMap.det_toSpanSingleton,abs_zero,ENNReal.ofReal_zero,
      lintegral_zero,nonpos_iff_eq_zero] at z
    rw [z]
    symm
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem m] with s h
    simp [q.critical w n h]
  simpa only [mul_one,lintegral_one,restrict_apply_univ] using lintegral_image_eq_lintegral_abs_deriv_mul
    m (q.derivative w) (q.injective w n) (fun _ => 1)

include q in
theorem critical_null [IsIsometricSMul G G] (u : Continuous F) (n : q.orientation = 0) :
    ∀ᵐ t : ℝ, (w,t) ∉ tube H.horizontal v F f K := by
  simp only [ae_iff,not_not,q.width w u]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem (q.time_measurable w u)] with s h
  simp [q.critical w n h]

end QINilpotent.PaperII.Crossing.Sheet
