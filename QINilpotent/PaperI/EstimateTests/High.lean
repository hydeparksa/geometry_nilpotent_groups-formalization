module

public import QINilpotent.PaperI.EstimateTests.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The estimates of Paper I §3 with a common random majorant for the
unit ball of high tests. The index of the majorant can be a scale in
a square estimate or in a bounded estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory PaperII.Weak

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace Ω]

/-- Sequence of weak pairings on the group. -/
abbrev Family (e : ExpChart G L) (μ : Measure Ω) :=
  ℕ → (Kernel e →ₗ[ℝ] Lp ℝ 2 μ)

variable {e : ExpChart G L} {μ : Measure Ω} [MeasurableSpace L]

/-- The order of moment cancellation is independent of the compact set.
The exceptional null set is allowed to depend on the test. -/
def Tested (P : (ℕ → Ω → ℝ) → Prop) (ν : Measure L) (m : ℕ) (u : Family e μ) : Prop :=
  ∀ K : Set L, IsCompact K → ∃ b : ℕ, ∃ B, P B ∧
    ∀ φ : Kernel e, Supported K φ → Cancels ν m φ → SmallTest b 1 φ →
      ∀ n : ℕ, ∀ᵐ ω ∂μ, |u n φ ω| ≤ B n ω

/-- The square and bounded versions of the high estimate differ only
in the condition P on the majorant. -/
def High (P : (ℕ → Ω → ℝ) → Prop) (ν : Measure L) (u : Family e μ) : Prop :=
  ∃ m : ℕ, Tested P ν m u

variable {P : (ℕ → Ω → ℝ) → Prop} {ν : Measure L} {m m' : ℕ} {u : Family e μ}

theorem Tested.mono (h : Tested P ν m u) (le : m ≤ m') : Tested P ν m' u := by
  intro K hK
  obtain ⟨b,B,hB,h⟩ := h K hK
  exact ⟨b,B,hB,fun φ hs hc => h φ hs (hc.mono le)⟩

theorem Tested.high (h : Tested P ν m u) : High P ν u := ⟨_,h⟩

end QINilpotent.PaperI.Estimates
