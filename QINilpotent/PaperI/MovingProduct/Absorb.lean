module

public import QINilpotent.PaperI.MovingProduct.Scale

/-! Changing one radius. Integrating its derivative by parts charges the outer density and the other factors separately. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

omit [IsInvInvariant μ] in
theorem absorb (χ : Kernel W.e) {R r δ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (step : r / R ≤ δ) {v : V}
    {f f' g g' : W.G → ℝ} (p : Directional W.e (W.i v) f f') (q : Directional W.e (W.i v) g g')
    {A B D : ℝ} (hf : ∀ x, |f x| ≤ A * r) (hg : ∀ x, |g x| ≤ B)
    (hg' : ∀ x, |g' x| ≤ D * (δ / r)) :
    |weight W μ χ R (fun x => f' x * g x)| ≤
      (OrthogonalAction.cost μ (testField W.H.smooth univ (W.i v) χ) * A * B +
        OrthogonalAction.cost μ χ * A * D) * δ := by
  let ψ := testField W.H.smooth univ (W.i v) χ
  have ha := (abs_nonneg _).trans (hf 1)
  have hA := nonneg_of_mul_nonneg_left ha hr
  have hB := (abs_nonneg _).trans (hg 1)
  have hC := OrthogonalAction.cost_nonneg μ ψ
  have eq := integrate_scale W μ hR χ (p.mul q)
  have c₀ : Continuous (fun x => f' x * g x) := p.deriv.mul q.cont
  have c₁ : Continuous (fun x => f x * g' x) := p.cont.mul q.deriv
  rw [weight_add W μ hR χ c₀ c₁] at eq
  have e₀ : |weight W μ ψ R (fun x => f x * g x)| ≤ OrthogonalAction.cost μ ψ * (A*r * B) := by
    refine weight_le W μ hR ψ (p.cont.mul q.cont) (fun x => ?_)
    rw [abs_mul]
    exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ha
  have e₁ : |weight W μ χ R (fun x => f x * g' x)| ≤
      OrthogonalAction.cost μ χ * (A*r * (D*(δ/r))) := by
    refine weight_le W μ hR χ c₁ (fun x => ?_)
    rw [abs_mul]
    exact mul_le_mul (hf x) (hg' x) (abs_nonneg _) ha
  rw [eq_sub_of_add_eq eq,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (e₁.trans_eq ?_))
  · rw [abs_div,abs_neg,abs_of_pos hR]
    refine (div_le_div_of_nonneg_right e₀ hR.le).trans ?_
    have h := mul_le_mul_of_nonneg_left step
      (show 0 ≤ OrthogonalAction.cost μ ψ * A * B by positivity)
    exact le_trans (le_of_eq (by ring)) h
  · field_simp

end QINilpotent.PaperI.Moving
