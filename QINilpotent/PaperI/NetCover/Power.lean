module

public import QINilpotent.PaperI.NetCover.Maximal

/-! A polynomial radius and an inverse polynomial mesh give polynomial cardinality. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set I} {f : I → E} {δ R : ℝ}

theorem power_cover {H : ℝ} (hH : 3 ≤ H) {k : ℕ} (d : ℕ)
    (bound : ∀ i ∈ S, ‖f i‖ ≤ H^k) : ∃ J : Finset I, (J : Set I) ⊆ S ∧
      (J.card : ℝ) ≤ H^((k+d+1)*finrank ℝ E) ∧
      ∀ i ∈ S, ∃ j ∈ J, dist (f i) (f j) ≤ (H^d)⁻¹ := by
  let δ := (H^d)⁻¹ / 2
  have hp : 0 < H := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨J,sub,card,near⟩ := parameter_cover hδ (by positivity) bound
  rw [show δ + δ = (H^d)⁻¹ from add_halves _] at near
  refine ⟨J,sub,card.trans ?_,near⟩
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have he : (δ + H^k)/δ = 1 + 2 * H^(k+d) := by
    rw [add_div,div_self hδ.ne',pow_add]
    dsimp only [δ]
    field_simp
  rw [he,pow_succ]
  have h1 := one_le_pow₀ (by linarith : 1 ≤ H) (n := k+d)
  nlinarith

end QINilpotent.PaperI.Geometry
