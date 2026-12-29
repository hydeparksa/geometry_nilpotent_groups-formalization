module

public import QINilpotent.PaperI.EstimateRaw.Scale

/-! A fixed finite Schwartz order is preserved under all dilations. Its
seminorm grows at most geometrically in the scale index. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Type*}
    {A : GradedScale e} {q a : ℝ} {hq : 1 < q} {W : Raw L Ω}

theorem jet_push {r B D : ℝ} (hr : 0 < r) (hr' : 1 ≤ r)
    (hd : 1 ≤ D) (h : ‖A.act r‖ ≤ D) (hi : ‖A.act r⁻¹‖ ≤ D)
    {f : 𝓢(L, ℝ)} {m : ℕ} (hf : JetBound m B f) :
    JetBound m (D^(m+m)*B) (A.push hr f) := by
  intro j hj x
  have hd' := zero_le_one.trans hd
  have hl : 1+‖x‖ ≤ D * (1+‖A.act r⁻¹ x‖) := by
    have le := ((A.act r).le_opNorm (A.act r⁻¹ x)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [A.inverse hr.ne'] at le
    rw [mul_add,mul_one]
    exact add_le_add hd le
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t => f (A.act r⁻¹ t)) :=
    (f.smooth ⊤).comp (A.act r⁻¹).contDiff
  have he : ‖iteratedFDeriv ℝ j (A.push hr f) x‖ ≤
      ‖iteratedFDeriv ℝ j f (A.act r⁻¹ x)‖ * D^m := by
    change ‖iteratedFDeriv ℝ j (fun t => (r^A.dim)⁻¹ • f (A.act r⁻¹ t)) x‖ ≤ _
    rw [jet_smul hg,abs_of_pos (by positivity)]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hr')))
    exact (jet_linear f.smooth' (A.act r⁻¹) x j).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hi j).trans (pow_le_pow_right₀ hd hj)) (norm_nonneg _))
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl m) he
    (norm_nonneg _) (by positivity)).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf j hj (A.act r⁻¹ x))
    (pow_nonneg hd' (m+m)))
  rw [mul_pow,pow_add]
  ring

theorem push_growth (A : GradedScale e) (hq : 1 < q) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j : ℕ, ∀ {f : 𝓢(L, ℝ)} {B : ℝ}, JetBound m B f →
      JetBound m (D^j * B) (A.push (pow_pos (zero_lt_one.trans hq) j) f) := by
  let d := max 1 (max ‖A.act q‖ ‖A.act q⁻¹‖)
  have hd : 1 ≤ d := le_max_left _ _
  refine ⟨d^(m+m),one_le_pow₀ hd,fun j {f B} hf => ?_⟩
  have h := A.power_bound hd ((le_max_left _ _).trans (le_max_right _ _)
    : ‖A.act q‖ ≤ d) j
  have k := A.power_bound hd ((le_max_right _ _).trans (le_max_right _ _)
    : ‖A.act q⁻¹‖ ≤ d) j
  rw [inv_pow] at k
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact jet_push _ (one_le_pow₀ hq.le) (one_le_pow₀ hd) h k hf

theorem scaled_order [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ} {m : ℕ} (A : GradedScale e) (hq : 1 < q) (ha : 0 < a)
    (ord : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(L, ℝ), ∀ B : ℝ, 0 < B →
      JetBound m B f → |u ω f| ≤ C * B) : FixedOrder μ (scaled A hq a u) := by
  obtain ⟨D,hD,g⟩ := push_growth A hq m
  refine ⟨m,?_⟩
  filter_upwards [ord] with ω hω
  obtain ⟨C,hC,k⟩ := hω
  intro n
  exact ⟨(a^n)⁻¹ * C * D^n,by positivity,fun f B hB hf => by
    rw [scaled_apply,abs_mul,abs_of_pos (by positivity),mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (k _ _ (by positivity) (g n hf)) (by positivity)⟩

end QINilpotent.PaperI.Estimates
