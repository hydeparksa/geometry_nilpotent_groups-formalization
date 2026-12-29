module

public import QINilpotent.PaperI.DetectScales.Chord

/-! Pass from uniform chord errors to one uniform slope approximation at every real length. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {Ω : Type*} {g : Ω → ℝ → ℝ} {ν B : ℝ}

theorem powers {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    x^(1-ν) = x * x^(-ν) := by
  rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]

theorem slope_step {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (h : |g x - x/(x*2) * g (x*2)| ≤ B * (x*2)^(1-ν)) :
    dist (g x / x) (g (x*2) / (x*2)) ≤ 2*B * ((x*2)^(-ν)) := by
  rw [Real.dist_eq,show g x / x - g (x*2) / (x*2) =
      (g x - x/(x*2) * g (x*2)) / x by field_simp,
    abs_div,abs_of_pos hx,div_le_iff₀ hx]
  rw [powers (by positivity : 0 < x*2)] at h
  exact h.trans_eq (by ring)

theorem slope_dyadic (hν : 0 < ν) (hb : 0 ≤ B) {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ l : ℝ, a ≤ l → ∀ ω, ∀ u : ℝ, |u| ≤ l →
      |g ω u - u/l * g ω l| ≤ B * l^(1-ν)) :
    ∃ (A : Ω → ℝ) (D : ℝ), 0 ≤ D ∧ ∀ ω (n : ℕ),
      |g ω (a*2^n) - (a*2^n)*A ω| ≤ D * (a*2^n)^(1-ν) := by
  have ha' := zero_lt_one.trans_le ha
  let r := (2:ℝ)^(-ν)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr' : 0 < r := by unfold r; positivity
  let f (ω : Ω) (n : ℕ) := g ω (a*2^n)/(a*2^n)
  have step (ω : Ω) (n : ℕ) : dist (f ω n) (f ω (n+1)) ≤ 2*B*a^(-ν) * r^n := by
    have le : a ≤ a*2^n :=
      le_mul_of_one_le_right ha'.le (one_le_pow₀ (by norm_num))
    have hx := ha'.trans_le le
    have h' := h (a*2^n*2) (by linarith) ω (a*2^n) (by rw [abs_of_pos hx]; linarith)
    unfold f
    rw [pow_succ,← mul_assoc]
    refine (slope_step hx h').trans ?_
    have eq : (a*2^n*2)^(-ν) = a^(-ν) * r^n * r := by
      rw [Real.mul_rpow (by positivity) (by norm_num),Real.mul_rpow ha'.le (by positivity),
        ← Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),
        Real.rpow_mul_natCast (by norm_num)]
    rw [eq,← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hr.le
  choose A hA using fun ω =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (step ω))
  refine ⟨A,2*B/(1-r),div_nonneg (by positivity) (by linarith),fun ω n => ?_⟩
  have hx : 0 < a*2^n := by positivity
  have h' := dist_le_of_le_geometric_of_tendsto _ _ hr (step ω) (hA ω) n
  have eq : (a*2^n)^(-ν) = a^(-ν) * r^n := by
    rw [Real.mul_rpow ha'.le (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
  rw [Real.dist_eq] at h'
  rw [show g ω (a*2^n) - (a*2^n) * A ω =
      (a*2^n) * (f ω n - A ω) by unfold f; field_simp,abs_mul,abs_of_pos hx,
    powers hx,eq]
  exact (mul_le_mul_of_nonneg_left h' hx.le).trans_eq (by ring)

end QINilpotent.PaperI.Moving
