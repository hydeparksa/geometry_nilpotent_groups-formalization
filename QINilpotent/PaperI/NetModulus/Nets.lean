module

public import QINilpotent.PaperI.NetModulus.Polynomial

/-! A controlled parametrisation supplies the required nets for every fixed word complexity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]
    {f : Ω → E → F} {g : Ω → E → U} {h : Ω → F → U}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} {S : ℝ → Set I} {r : I → ℝ} {y : I → Ω → F}

theorem Controlled.net (p : Controlled f) (code : I → E) {k b : ℕ} (hk : 0 < k)
    (size : ∀ᶠ H : ℝ in atTop, ∀ i ∈ S H, ‖code i‖ ≤ H^k)
    (rad : ∀ᶠ H : ℝ in atTop, ∀ i ∈ S H, H ≤ r i ∧ r i ≤ H^b)
    (realises : ∀ᶠ H : ℝ in atTop, ∀ i ∈ S H, ∀ ω, f ω (code i) = y i ω) :
    ∃ m : ℕ, ∀ᶠ H : ℝ in atTop, ∃ J : Finset I,
      (J.card : ℝ) ≤ H^m ∧ (∀ j ∈ J, H ≤ r j) ∧
      ∀ i ∈ S H, H ≤ r i ∧ ∃ j ∈ J, r j ≤ 2 * r i ∧ ∀ ω, dist (y i ω) (y j ω) ≤ 1 := by
  obtain ⟨d,h⟩ := p.change 0
  apply net_on code size rad (d := k*d)
  have t : Tendsto (fun H : ℝ => H^k) atTop atTop := tendsto_pow_atTop hk.ne'
  filter_upwards [t.eventually h,size,realises] with H hc hs he i hi j hj hd ω
  rw [← he i hi ω,← he j hj ω]
  rw [pow_mul] at hd
  simpa only [pow_zero,inv_one] using hc ω _ _ (hs _ hi) (hs _ hj) hd

end QINilpotent.PaperI.Geometry
