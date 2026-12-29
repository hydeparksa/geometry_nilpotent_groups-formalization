module

public import QINilpotent.PaperI.EstimateShell.Telescope

/-! Uniform estimates for derivatives of the rescaled uncut tails on the
support of each shell. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L]
namespace GradedScale
variable (A : GradedScale e) {q : ℝ} (hq : 1 < q)

theorem shell_radius :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j : ℕ, ∀ x ∈ tsupport
      (value (if j = 0 then core e else A.shell hq)),
      q^j ≤ D * (1+‖A.act (q^j) x‖) := by
  obtain ⟨C,hC,h⟩ := A.lower
  obtain ⟨ε,hε,k⟩ := A.shell_away hq
  refine ⟨max 1 (C/ε),le_max_left _ _,fun j x hx => ?_⟩
  have hr := one_le_pow₀ (n := j) hq.le
  by_cases hj : j = 0
  · rw [hj,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by simp)
  rw [ite_eq_right hj] at hx
  have le : q^j * ε ≤ C * ‖A.act (q^j) x‖ :=
    (mul_le_mul_of_nonneg_left (k _ hx) (zero_le_one.trans hr)).trans (h _ hr x)
  calc
    _ ≤ C/ε * ‖A.act (q^j) x‖ := by rw [div_mul_eq_mul_div,le_div_iff₀ hε]; exact le
    _ ≤ _ := mul_le_mul (le_max_right _ _) (by simp) (norm_nonneg _) (by positivity)

omit [FiniteDimensional ℝ L] in
include hq in
theorem upper_power (A : GradedScale e) : ∃ d : ℕ, ∀ j : ℕ, ‖A.act (q^j)‖ ≤ (q^j)^d := by
  obtain ⟨d,_,hd⟩ := exists_nat_pow_near (le_max_left 1 ‖A.act q‖) hq
  refine ⟨d+1,fun j => ?_⟩
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact A.power_bound (one_le_pow₀ hq.le) ((le_max_right _ _).trans hd.le) j

theorem shell_jet (b : ℕ) :
    ∃ (m : ℕ) (D : ℝ), 0 < D ∧ ∀ {f : 𝓢(L, ℝ)} {B : ℝ}, JetBound m B f →
      ∀ j : ℕ, ∀ x ∈ tsupport (value (if j = 0 then core e else A.shell hq)),
        ∀ n ≤ b, ‖iteratedFDeriv ℝ n
          (fun y => (q^j)^A.dim * f (A.act (q^j) y)) x‖ ≤ D * B := by
  obtain ⟨D,hD,r⟩ := A.shell_radius hq
  obtain ⟨d,hd⟩ := A.upper_power hq
  let m := b + (A.dim + d*b)
  refine ⟨m,D^m,by positivity,fun {f B} hf j x hx n hn => ?_⟩
  have hR := one_le_pow₀ (n := j) hq.le
  have eR := zero_lt_one.trans_le hR
  have sm : ContDiff ℝ ∞ (fun t => f (A.act (q^j) t)) := f.smooth'.comp (A.act _).contDiff
  change ‖iteratedFDeriv ℝ n (fun t => (q^j)^A.dim • f (A.act (q^j) t)) x‖ ≤ _
  rw [jet_smul sm,abs_of_pos (pow_pos eR _)]
  have he : ‖A.act (q^j)‖^n ≤ ((q^j)^d)^b :=
    (pow_le_pow_left₀ (norm_nonneg _) (hd j) _).trans (pow_le_pow_right₀ (one_le_pow₀ hR) hn)
  have le := (jet_linear f.smooth' (A.act (q^j)) x n).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left le (pow_nonneg eR.le A.dim)).trans
  rw [mul_comm _ (((q^j)^d)^b),← mul_assoc,← pow_mul (q^j) d b,← pow_add]
  have lt : (q^j)^(A.dim+d*b) ≤ D^m * (1+‖A.act (q^j) x‖)^m := by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ hR (Nat.le_add_left _ b)).trans (pow_le_pow_left₀ eR.le (r _ _ hx) _)
  apply (mul_le_mul_of_nonneg_right lt (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n (hn.trans (Nat.le_add_right _ _)) _) (by positivity)

end GradedScale

end QINilpotent.PaperI.Estimates
