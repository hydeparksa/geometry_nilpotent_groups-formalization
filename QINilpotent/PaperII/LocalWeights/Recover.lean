module

public import QINilpotent.PaperII.LocalWeights.Probe

/-! Recover a source density at its Lebesgue points. Normalise the
pulled-back bumps by their own source integrals. The unknown
normalisation will cancel when two densities are compared. -/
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

def Typical (μ : Measure E) (a : E → ℝ) (x : E) : Prop :=
  Tendsto (fun r => ⨍ z in closedBall x r, ‖a z - a x‖ ∂μ) (𝓝[>] 0) (𝓝 0)

theorem typical (t : Bounded a) : ∀ᵐ x ∂μ, Typical μ a x := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub t.local] with x q
  exact q.comp (Besicovitch.tendsto_filterAt μ x)

omit [BorelSpace E] in
theorem ball_pos (μ : Measure E) [IsAddHaarMeasure μ] (x : E) (p : 0 < r) :
    0 < μ.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos μ x p).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem ratio_bound (η : ContDiffBump x) (p : LipschitzWith k h)
    {n : ℕ} (a : radius n ≤ η.rIn) (m : 0 < R) (z : E) :
    |localise η h (probe (h x) k n) z / ∫ y, localise η h (probe (h x) k n) y ∂μ| ≤
      R ^ finrank ℝ E / μ.real (closedBall x (R * radius n)) := by
  have b := mass_bound (μ := μ) η p a
  have u := (ball_pos μ x (radius_pos n)).trans_le b
  have v := mul_pos m (radius_pos n)
  rw [abs_div,abs_of_pos u,div_le_div_iff₀ u (ball_pos μ x v)]
  have l : |localise η h (probe (h x) k n) z| ≤ 1 := by
    rw [localise,abs_of_nonneg (mul_nonneg η.nonneg (probe (h x) k n).nonneg)]
    exact (mul_le_of_le_one_left (probe _ _ _).nonneg η.le_one).trans (probe _ _ _).le_one
  refine le_trans (mul_le_of_le_one_left (measureReal_nonneg) l) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity))
  rw [μ.addHaar_real_closedBall _ v.le,μ.addHaar_real_closedBall _ (radius_pos n).le,
    mul_pow,mul_assoc]

noncomputable def sample (μ : Measure E) (η : ContDiffBump x) (h : E → W)
    (a : E → ℝ) (φ : W → ℝ) := ∫ z, a z * localise η h φ z ∂μ

theorem recover (t : Typical μ a x) (b : Bounded a) (p : LipschitzWith k h)
    (u : Lower η h C) (c : 0 < C) :
    Tendsto (fun n => sample μ η h a (probe (h x) k n) /
      ∫ y, localise η h (probe (h x) k n) y ∂μ) atTop (𝓝 (a x)) := by
  let R := C * (2*(k+1:ℝ))
  have m : 0 < R := by unfold R; positivity
  let g (n : ℕ) (z : E) := localise η h (probe (h x) k n) z /
    ∫ y, localise η h (probe (h x) k n) y ∂μ
  have z : Tendsto (fun n => R * radius n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_nhdsWithin_iff.mp shrink).1.const_mul R,
      Eventually.of_forall fun n => mul_pos m (radius_pos n)⟩
  have q := (tendsto_nhdsWithin_iff.mp shrink).1.eventually (ge_mem_nhds η.rIn_pos)
  have w : Tendsto (fun n => ∫ y, g n y ∂μ) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [q] with n v
    unfold g
    rw [integral_div,div_self ((ball_pos μ x (radius_pos n)).trans_le (mass_bound η p v)).ne']
  have l := tendsto_integral_smul_of_tendsto_average_norm_sub (R ^ finrank ℝ E) (t.comp z)
    (Eventually.of_forall fun _ => b.local.integrableOn_isCompact (isCompact_closedBall _ _))
    w (Eventually.of_forall fun n y v => u.support c k n (left_ne_zero_of_mul
      (by rw [← div_eq_mul_inv]; exact v))) (q.mono fun _ r => ratio_bound η p r m)
  apply l.congr
  intro n
  unfold g sample
  simp_rw [smul_eq_mul,div_mul_eq_mul_div,mul_comm _ (a _),integral_div]

end QINilpotent.PaperII.LocalWeights
