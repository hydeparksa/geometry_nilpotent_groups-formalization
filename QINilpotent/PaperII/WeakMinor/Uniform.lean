module

public import QINilpotent.PaperII.WeakMinor.Laplace

/-! Equi-Lipschitz pointwise convergence is uniform on the
support of a test. Keep the filter arbitrary so one common
ultrafilter can be used for all the leaves. -/
@[expose] public section
namespace QINilpotent.PaperII.WeakMinor
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {a b χ f g : E → ℝ} {Y : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin (d+1)}
    {u : Fin (d+1) → E → ℝ} {r : Fin d → E → ℝ}
variable {F : ℕ → E → ℝ} {Y' : ℕ → E → E} {U : Filter ℕ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem uniform (l : ∀ n, LipschitzWith k (F n)) (b : LipschitzWith k f)
    (t : ∀ x, Tendsto (fun n => F n x) U (𝓝 (f x))) {S : Set E} (c : IsCompact S) :
    TendstoUniformlyOn F f U S := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact c).mp
  suffices v : TendstoLocallyUniformly F f U from v.tendstoLocallyUniformlyOn
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε r x
  have p := (show Continuous (fun y => (k:ℝ) * dist y x) by fun_prop).continuousAt (x := x)
  refine ⟨{y | (k:ℝ) * dist y x < ε / 3},p.preimage_mem_nhds
    (gt_mem_nhds (by simpa using div_pos r (by norm_num : (0:ℝ) < 3))),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (t x) (ε/3) (by positivity)] with n e y m
  have q := (l n).dist_le_mul y x
  change (k:ℝ) * dist y x < ε / 3 at m
  rw [dist_comm (F n y)] at q
  rw [dist_comm] at e
  exact lt_of_le_of_lt (dist_triangle4 _ (f x) (F n x) _) (by linarith [b.dist_le_mul y x])

theorem estimate (l : Continuous f) (m : Continuous g) (b : Leaf.Field Y) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) {C ε : ℝ} (n : 0 ≤ ε)
    (h : ∀ x, ‖Y x‖ ≤ C) (t : ∀ x ∈ tsupport χ, dist (g x) (f x) < ε) :
    dist (∫ x, f x * fderiv ℝ χ x (Y x) ∂μ) (∫ x, g x * fderiv ℝ χ x (Y x) ∂μ) ≤
      ε * ((∫ x, ‖fderiv ℝ χ x‖ ∂μ) * C) := by
  have d := (c.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (p.fderiv ℝ) (μ := μ)
  rw [dist_eq_norm,← integral_sub (int l b c p) (int m b c p),← integral_mul_const,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((d.norm.mul_const C).const_mul ε)
  filter_upwards with x
  by_cases a : x ∈ tsupport χ
  · rw [← sub_mul,norm_mul,← dist_eq_norm,dist_comm]
    exact mul_le_mul (t x a).le (((fderiv ℝ χ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))) (norm_nonneg _) n
  simp [fderiv_of_notMem_tsupport ℝ a]

theorem against_fields (l : ∀ n, LipschitzWith k (F n)) (b : LipschitzWith k f)
    (t : ∀ x, Tendsto (fun n => F n x) U (𝓝 (f x))) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) (a : ∀ n, Leaf.Field (Y' n)) {C : ℝ} (h : ∀ n x, ‖Y' n x‖ ≤ C) :
    Tendsto (fun n => (∫ x, F n x * fderiv ℝ χ x (Y' n x) ∂μ) -
      ∫ x, f x * fderiv ℝ χ x (Y' n x) ∂μ) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  let M := (∫ x, ‖fderiv ℝ χ x‖ ∂μ) * C
  have v : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ * M < ε :=
    ((continuous_id.mul_const M).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using pos))
  obtain ⟨δ,w,r⟩ := (Eventually.and (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin) v).exists
  have z : 0 < δ := w
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform l b t p) δ z] with n q
  rw [dist_zero_right,← dist_eq_norm]
  exact (estimate (l n).continuous b.continuous (a n) c p z.le (h n) q).trans_lt r

end QINilpotent.PaperII.WeakMinor
