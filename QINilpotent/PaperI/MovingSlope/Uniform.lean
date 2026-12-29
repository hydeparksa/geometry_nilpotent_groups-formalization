module

public import QINilpotent.PaperI.MovingSlope.Dyadic

/-! Uniform errors at all signed lengths and convergence of slopes, including at a moving centre. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {Ω : Type*} {g : Ω → ℝ → ℝ} {ν B : ℝ}

theorem slope_uniform (hν : 0 < ν) (hn : ν < 1) (hb : 0 ≤ B)
    (h : ∀ᶠ l : ℝ in atTop, ∀ ω, ∀ u : ℝ, |u| ≤ l →
      |g ω u - u/l * g ω l| ≤ B * l^(1-ν)) :
    ∃ (A : Ω → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ ω (t : ℝ),
      |g ω t - t * A ω| ≤ C * (1+|t|)^(1-ν) := by
  obtain ⟨a,hs⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (1:ℝ)))
  have ha := (hs a le_rfl).2
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨A,D,hD,dy⟩ := slope_dyadic (g := g) hν hb ha (fun _ hl => (hs _ hl).1)
  refine ⟨A,(B+D) * (a*2)^(1-ν),by positivity,fun ω t => ?_⟩
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (by linarith [abs_nonneg t] : 1 ≤ 1+|t|)
    (by norm_num : (1:ℝ) < 2)
  let r := a * 2^(n+1)
  have har : a ≤ r := le_mul_of_one_le_right ha'.le (one_le_pow₀ (by norm_num))
  have hr := ha'.trans_le har
  have ht : |t| ≤ r := (show |t| ≤ 2^(n+1) by linarith).trans
    (le_mul_of_one_le_left (by positivity) ha)
  have h₁ := (hs r har).1 ω t ht
  have h₂ : |t/r * (g ω r - r * A ω)| ≤ D * r^(1-ν) := by
    rw [abs_mul]
    have he : |t/r| ≤ 1 := by rw [abs_div,abs_of_pos hr]; exact div_le_one_of_le₀ ht hr.le
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (dy ω (n+1))
  have h₃ : r ≤ a*2*(1+|t|) := by
    unfold r
    rw [pow_succ,mul_comm ((2:ℝ)^n),← mul_assoc]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  rw [show g ω t - t * A ω = (g ω t - t/r * g ω r) + t/r * (g ω r - r * A ω) by
    field_simp; ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul,mul_assoc (B+D) _ ((1+|t|)^(1-ν)),← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h₃ (by linarith)) (by positivity)

theorem slope_error {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {f A : ι → ℝ} (hν : 0 < ν) (hn : ν < 1) (hb : 0 ≤ B)
    (h : ∀ i, |f i - r i * A i| ≤ B * (1+|r i|)^(1-ν)) :
    Tendsto (fun i => dist (f i / r i) (A i)) l (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop hν).comp hr).const_mul (B * (2:ℝ)^(1-ν))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hr.eventually (eventually_ge_atTop (1:ℝ))] with i hi
  have hp := zero_lt_one.trans_le hi
  have he := h i
  rw [abs_of_pos hp] at he
  rw [Real.dist_eq,show f i / r i - A i = (f i - r i * A i) / r i by field_simp,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hl := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + r i)
    (by linarith : 1 + r i ≤ 2 * r i) (by linarith : 0 ≤ 1-ν)
  rw [Real.mul_rpow (by norm_num) hp.le,powers hp] at hl
  change _ ≤ B * (2:ℝ)^(1-ν) * (r i)^(-ν) * r i
  exact he.trans ((mul_le_mul_of_nonneg_left hl hb).trans_eq (by ring))

end QINilpotent.PaperI.Moving
