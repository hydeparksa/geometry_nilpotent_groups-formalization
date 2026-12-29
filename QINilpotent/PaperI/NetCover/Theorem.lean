module

public import QINilpotent.PaperI.NetCover.Power

/-! Keep the radius as an additional parameter. Centres retain the constraints and have comparable radii. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω U : Type*} [PseudoMetricSpace U] {r : I → ℝ} {S : ℝ → Set I}
    {y : I → Ω → U}

theorem net_on (f : I → E) {k b d : ℕ}
    (size : ∀ᶠ H : ℝ in atTop, ∀ i ∈ S H, ‖f i‖ ≤ H^k)
    (rad : ∀ᶠ H : ℝ in atTop, ∀ i ∈ S H, H ≤ r i ∧ r i ≤ H^b)
    (close : ∀ᶠ H : ℝ in atTop, ∀ i ∈ S H, ∀ j ∈ S H, dist (f i) (f j) ≤ (H^d)⁻¹ →
      ∀ ω, dist (y i ω) (y j ω) ≤ 1) :
    ∃ m : ℕ, ∀ᶠ H : ℝ in atTop, ∃ J : Finset I,
      (J.card : ℝ) ≤ H^m ∧ (∀ j ∈ J, H ≤ r j) ∧
      ∀ i ∈ S H, H ≤ r i ∧ ∃ j ∈ J, r j ≤ 2 * r i ∧ ∀ ω, dist (y i ω) (y j ω) ≤ 1 := by
  let g := fun i => (r i,f i)
  refine ⟨(max b k + d + 1)*finrank ℝ (ℝ × E),?_⟩
  filter_upwards [size,rad,close,eventually_ge_atTop (3 : ℝ)] with H hs hr hc hH
  have hp : 1 ≤ H := by linarith
  have bound : ∀ i ∈ S H, ‖g i‖ ≤ H^max b k := by
    intro i hi
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg
      ((zero_le_one.trans hp).trans (hr i hi).1)]
    exact max_le ((hr i hi).2.trans (pow_le_pow_right₀ hp (le_max_left _ _)))
      ((hs i hi).trans (pow_le_pow_right₀ hp (le_max_right _ _)))
  obtain ⟨J,sub,card,near⟩ := power_cover hH d bound
  refine ⟨J,card,fun j hj => (hr j (sub hj)).1,fun i hi => ⟨(hr i hi).1,?_⟩⟩
  obtain ⟨j,hj,hij⟩ := near i hi
  rw [Prod.dist_eq] at hij
  obtain ⟨ht,hu⟩ := max_le_iff.mp hij
  refine ⟨j,hj,?_,hc i hi j (sub hj) hu⟩
  have hv : dist (r i) (r j) ≤ 1 := ht.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
  rw [Real.dist_eq] at hv
  linarith [(abs_le.mp hv).1,(hr i hi).1]

end QINilpotent.PaperI.Geometry
