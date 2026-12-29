module

public import QINilpotent.PaperI.HeatRandom.Represent

/-! Transport the majorant together with the unknown. Cancellation of the strictly positive factor then restores the original estimate, with its original majorant condition. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap
open Heat

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {W : Raw L Ω}
variable {P : (ℕ → Ω → ℝ) → Prop} [MeasurableSpace L] {ν : Measure L} {m : ℕ}
    {r : ℕ → Ω → ℝ}

namespace Localise

def scaledCost (P : (ℕ → Ω → ℝ) → Prop) (r : ℕ → Ω → ℝ) (D : ℕ → Ω → ℝ) : Prop :=
  ∃ B, P B ∧ ∀ n o, D n o = r n o * B n o

omit [MeasurableSpace Ω] in
theorem costs (C : Costs P) (r : ℕ → Ω → ℝ) : Costs (scaledCost P r) where
  zero := ⟨0,C.zero,by simp⟩
  add := by
    rintro D D' ⟨X,p,h⟩ ⟨Y,q,g⟩
    exact ⟨X+Y,C.add p q,by simp [mul_add,h,g]⟩
  scale := by
    rintro D ⟨X,p,h⟩ c
    exact ⟨_,C.scale p c,fun n o => by dsimp; rw [h,mul_left_comm]⟩

omit [IsProbabilityMeasure μ] in
theorem tested (pos : ∀ n o, 0 < r n o) :
    RawTested e μ (scaledCost P r) ν m (times r W) ↔ RawTested e μ P ν m W := by
  constructor
  · intro h K hK
    obtain ⟨j,D,⟨B,hB,e⟩,le⟩ := h K hK
    refine ⟨j,B,hB,?_⟩
    filter_upwards [le] with o t
    intro n φ s c a
    have d := t n φ s c a
    change |r n o * _| ≤ D n o at d
    rwa [e,abs_mul,abs_of_pos (pos n o),mul_le_mul_iff_right₀ (pos n o)] at d
  intro h K hK
  obtain ⟨j,B,hB,le⟩ := h K hK
  refine ⟨j,fun n o => r n o * B n o,⟨B,hB,fun _ _ => rfl⟩,?_⟩
  filter_upwards [le] with o t
  intro n φ s c a
  change |r n o * W n o (asSchwartz φ)| ≤ r n o * B n o
  rw [abs_mul,abs_of_pos (pos n o),mul_le_mul_iff_right₀ (pos n o)]
  exact t n φ s c a

end Localise

end QINilpotent.PaperI.Estimates
