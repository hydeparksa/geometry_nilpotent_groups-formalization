module

public import QINilpotent.PaperI.EstimateRapid.Linear

/-! Pullback by a fixed smooth map with temperate growth and a temperate
left inverse. In the convolution argument both maps are polynomial. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem weight_growth {g : E → F} (hg : Function.HasTemperateGrowth g) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ x, (1+‖g x‖)^k ≤ C * (1+‖x‖)^m := by
  obtain ⟨m,C,hC,h⟩ := hg.norm_iteratedFDeriv_le_uniform 0
  refine ⟨m*k,(1+C)^k,by positivity,fun x => ?_⟩
  have b := h 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at b
  rw [pow_mul,← mul_pow,add_mul,one_mul]
  exact pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (by simp)) b) _

theorem Rapid.change {f : I → F → W} (h : Rapid z f) {g : E → F} {a : F → E}
    (hg : Function.HasTemperateGrowth g) (ha : Function.HasTemperateGrowth a)
    (inv : ∀ x, a (g x) = x) : Rapid z (fun i x => f i (g x)) := by
  apply Rapid.of_bound (fun i => (h.smooth i).comp hg.1)
  intro k n
  obtain ⟨m,C,hC,hg'⟩ := hg.norm_iteratedFDeriv_le_uniform n
  obtain ⟨r,B,hB,ha'⟩ := weight_growth ha (k+m*n)
  obtain ⟨d,hd⟩ := h.jet r n
  refine ⟨d,(n.factorial:ℝ)*(1+C)^n*B,fun i x => ?_⟩
  let D := (1+C)*(1+‖x‖)^m
  have le : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by simp [hC]) (one_le_pow₀ (by simp))
  have b (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) : ‖iteratedFDeriv ℝ j g x‖ ≤ D^j := by
    refine (hg' _ hn _).trans (le_trans ?_ (le_self_pow₀ le (by omega : j ≠ 0)))
    exact mul_le_mul_of_nonneg_right (by linarith : C ≤ 1+C) (by positivity)
  have he := ha' (g x)
  rw [inv] at he
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_le (h.smooth i) hg.1
    (by simp : (n : ℕ∞ω) ≤ ∞) x (fun j hj => hd i j hj _) b)
    (by positivity : 0 ≤ (1+‖x‖)^k)).trans
  calc
    _ = ↑n.factorial * (1+C)^n * ((2+|z i|)^d / (1+‖g x‖)^r) * (1+‖x‖)^(k+m*n) := by
      unfold D
      rw [mul_pow,pow_add,pow_mul]
      ring
    _ ≤ ↑n.factorial * (1+C)^n * ((2+|z i|)^d / (1+‖g x‖)^r) *
        (B * (1+‖g x‖)^r) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

end QINilpotent.PaperI.Estimates
