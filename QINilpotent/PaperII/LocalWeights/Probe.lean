module

public import QINilpotent.PaperII.OrbitForms.Membership
public import QINilpotent.PaperII.Polynomial.Primitive

/-! Localise a small target bump by a fixed source cutoff.
The upper Lipschitz estimate controls its mass from below.
The lower estimate at the centre controls its support. -/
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

def Lower (η : ContDiffBump x) (h : E → W) (C : ℝ) : Prop :=
  ∀ z ∈ tsupport η, dist z x ≤ C * dist (h z) (h x)

noncomputable def radius (n : ℕ) := 1 / (n+1 : ℝ)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem shrink : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall radius_pos⟩

noncomputable def probe (y : W) (k : ℝ≥0) (n : ℕ) : ContDiffBump y :=
  ⟨(k+1:ℝ) * radius n,2*((k+1:ℝ)* radius n),
    mul_pos (by positivity) (radius_pos n),lt_two_mul_self
      (mul_pos (by positivity) (radius_pos n))⟩

noncomputable def localise (η : ContDiffBump x) (h : E → W) (φ : W → ℝ) (z : E) :=
  η z * φ (h z)

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem localise_int (η : ContDiffBump x) (p : Continuous h) (s : Continuous φ) :
    Integrable (localise η h φ) μ :=
  (η.continuous.mul (s.comp p)).integrable_of_hasCompactSupport η.hasCompactSupport.mul_right

theorem mass_bound (η : ContDiffBump x) (p : LipschitzWith k h)
    {n : ℕ} (a : radius n ≤ η.rIn) :
    μ.real (closedBall x (radius n)) ≤ ∫ z, localise η h (probe (h x) k n) z ∂μ := by
  rw [← integral_indicator_one measurableSet_closedBall]
  have s (z) : 0 ≤ localise η h (probe (h x) k n) z := mul_nonneg η.nonneg
    (probe (h x) k n).nonneg
  apply integral_mono_of_nonneg _ (localise_int η p.continuous (probe _ _ _).continuous)
  · filter_upwards with z
    by_cases q : z ∈ closedBall x (radius n)
    · rw [indicator_of_mem q]
      have m := η.one_of_mem_closedBall (closedBall_subset_closedBall a q)
      have u : h z ∈ closedBall (h x) (probe (h x) k n).rIn :=
        (p.dist_le_mul z x).trans (mul_le_mul (by simp : (k:ℝ) ≤ k+1)
          (mem_closedBall.mp q) dist_nonneg (by positivity))
      rw [localise,m,(probe _ _ _).one_of_mem_closedBall u,one_mul]
      exact le_rfl
    rw [indicator_of_notMem q]
    exact s z
  · filter_upwards with z
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [MeasurableSpace E] [BorelSpace E] in
theorem Lower.support (u : Lower η h C) (c : 0 < C) (k : ℝ≥0) (n : ℕ) :
    Function.support (localise η h (probe (h x) k n)) ⊆
      closedBall x (C * (2*(k+1:ℝ)) * radius n) := by
  intro z a
  obtain ⟨s,t⟩ := mul_ne_zero_iff.mp a
  have b : h z ∈ Function.support (probe (h x) k n) := t
  rw [ContDiffBump.support_eq] at b
  rw [mem_closedBall,mul_assoc,mul_assoc]
  exact (u z (subset_tsupport _ s)).trans (mul_le_mul_of_nonneg_left (mem_ball.mp b).le c.le)

end QINilpotent.PaperII.LocalWeights
