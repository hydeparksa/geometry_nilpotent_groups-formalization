module

public import QINilpotent.PaperII.Gradient.Generator

/-! At small scales the averages converge strongly to the identity.
At large scales we need only the differentiated averages. Their norm
is bounded by a fixed constant times the reciprocal of the scale. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    {D : Dilations G}

omit [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem fine_scale (D : Dilations G) (y : G) :
    Tendsto (fun n : ℕ => D.δ ((2 : ℝ)^(-(n : ℤ))) y) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const (dist y 1)
  rw [zero_mul] at t
  apply t.congr
  intro n
  rw [← map_one (D.δ ((2 : ℝ)^(-(n : ℤ)))),D.scale (by positivity)]
  simp

theorem approximate (D : Dilations G) {φ : Kernel e} (mass : (∫ g, φ.val g ∂μ) = 1) (u : E) :
    Tendsto (fun n : ℕ => (ρ.dyadic D (-(n : ℤ))).average μ φ u) atTop (𝓝 u) := by
  let F (n : ℕ) (g : G) := φ.val g • (ρ.dyadic D (-(n : ℤ))).act g u
  have bp := (test_cont φ).integrable_of_hasCompactSupport (μ := μ) (test_compact φ)
  have lim : Tendsto (fun n => ∫ g, F n g ∂μ) atTop (𝓝 (∫ g, φ.val g • u ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun g => ‖φ.val g‖ * ‖u‖)
      (fun n => ((ρ.dyadic D _).integrable μ φ u).aestronglyMeasurable)
      (bp.norm.mul_const _) (fun n => ae_of_all _ fun g => ?_) (ae_of_all _ fun g => ?_)
    · dsimp only [F]
      rw [norm_smul,OrthogonalAction.norm]
    · have h := (ρ.cont u).tendsto 1 |>.comp (fine_scale D g)
      rw [ρ.one] at h
      exact tendsto_const_nhds.smul h
  rw [integral_smul_const,mass,one_smul] at lim
  exact lim

omit [CompleteSpace E] in
theorem coarse (D : Dilations G) (φ : Kernel e) (u : E) :
    Tendsto (fun n : ℕ => ((2 : ℝ)^(n : ℤ))⁻¹ • (ρ.dyadic D (n : ℤ)).average μ φ u)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const (cost μ φ * ‖u‖)
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  simp only [norm_smul,norm_inv,zpow_natCast,norm_pow,Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 2),Function.comp_apply]
  exact mul_le_mul_of_nonneg_left ((ρ.dyadic D n).young μ φ u) (by positivity)

end OrthogonalAction

section Telescope

variable {E : Type*} [NormedAddCommGroup E]

theorem telescope_integer (f : ℤ → E) {j k : ℤ} (le : j ≤ k) :
    ∑ i ∈ Finset.Ico j k, (f i - f (i+1)) = f j - f k := by
  obtain ⟨n,rfl⟩ := Int.le.dest le
  clear le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← Finset.insert_Ico_right_eq_Ico_add_one
      (show j ≤ j + n by omega),Finset.sum_insert (by simp),ih]
    abel

theorem telescope_bound {f : ℤ → E} {C : ℝ} (t : Tendsto (fun n : ℕ => f n) atTop (𝓝 0))
    (h : ∀ s : Finset ℤ, ‖∑ j ∈ s, (f j - f (j+1))‖ ≤ C) (k : ℕ) :
    ‖f (-(k : ℤ))‖ ≤ C := by
  have lim := (tendsto_const_nhds (x := f (-(k : ℤ)))).sub t
  rw [sub_zero] at lim
  refine le_of_tendsto lim.norm (Eventually.of_forall fun n => ?_)
  rw [← telescope_integer f (show -(k : ℤ) ≤ n by omega)]
  exact h _

end Telescope
end QINilpotent.PaperII
