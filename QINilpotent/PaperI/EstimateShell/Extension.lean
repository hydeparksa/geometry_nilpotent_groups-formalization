module

public import QINilpotent.PaperI.EstimateShell.Size
public import QINilpotent.PaperI.EstimateTests.Square
public import QINilpotent.PaperI.ListSquare.Shift

/-! Extension of compact estimates to Schwartz kernels for the rescaled
right derivatives. The scale exponent of such a derivative can be made
negative, so only a geometric convolution is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

open Scaling

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Type*}
    {A : GradedScale e} {q a : ℝ} {hq : 1 < q} {W : Raw L Ω}
    [MeasurableSpace Ω] {μ : Measure Ω}

/-- A single Schwartz seminorm with a single random square majorant. -/
def SchwartzSquare (μ : Measure Ω) (W : Raw L Ω) : Prop :=
  ∃ (m : ℕ) (B : ℕ → Ω → ℝ), Square μ B ∧ ∀ᵐ ω ∂μ, ∀ n f, ∀ b : ℝ, 0 < b →
    JetBound m b (f : 𝓢(L, ℝ)) → |W n ω f| ≤ b * B n ω

omit [MeasurableSpace Ω] in
theorem shell_bound [FiniteDimensional ℝ L] (h : ExactScale A hq a W)
    (ha : 0 ≤ a) (n : ℕ) (ω : Ω) (f : 𝓢(L, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {B : ℕ → ℝ} (s : Summable (fun j => a^j * |B (n+j)|))
    (t : ∀ j, |W (n+j) ω (asSchwartz (A.piece hq j f))| ≤ c * B (n+j)) :
    |W n ω f| ≤ c * ∑' j, a^j * |B (n+j)| := by
  apply le_of_tendsto (((W n ω).continuous.tendsto _).comp (A.cap_limit hq f)).abs
  refine Eventually.of_forall fun N => ?_
  change |W n ω (A.cap (q^N)⁻¹ f)| ≤ _
  rw [← A.telescope hq, _root_.map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (s.sum_le_tsum (Finset.range (N+1)) (fun _ _ => by positivity)) hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [h,abs_mul,abs_of_nonneg (pow_nonneg ha j),mul_left_comm c]
  exact mul_le_mul_of_nonneg_left ((t j).trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) hc)) (pow_nonneg ha j)

theorem RawTested.schwartz [FiniteDimensional ℝ L] [MeasurableSpace L]
    [IsProbabilityMeasure μ] {ν : Measure L} (t : RawTested e μ (Square μ) ν 0 W)
    (h : ExactScale A hq a W) (ha : 0 ≤ a) (ha' : a < 1) :
    SchwartzSquare μ W := by
  obtain ⟨b,B,hB,f⟩ := t.bound (A.compact_window hq)
  obtain ⟨m,C,hC,hc⟩ := A.piece_size hq b
  refine ⟨m,_,(hB.geometric ha ha').scale C,?_⟩
  filter_upwards [f,ae_all_iff.mpr (hB.summable ha ha')] with ω hω hs
  intro n g k hk hg
  rw [mul_left_comm k C,← mul_assoc]
  exact shell_bound h ha n ω g (mul_pos hC hk).le (B := fun j => B j ω) (hs n) fun j =>
    hω _ _ (A.piece_window hq j g) (.trivial _ _) _ (mul_pos hC hk) (hc hk hg j)

end QINilpotent.PaperI.Estimates
