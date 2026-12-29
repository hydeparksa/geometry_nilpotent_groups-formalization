module

public import QINilpotent.PaperI.EstimatePerturb.Finite

/-! Paper I, the finite descent for perturbations with a positive weight
gap. The solve and error estimates are used only along positive common
height shifts of a single vector, including height zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


open Areas Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β γ : Type*}
    [MeasurableSpace L] {ν : Measure L} {P : (ℕ → Ω → ℝ) → Prop}
    {u : Family e μ} {h k : ℝ} {m : ℕ}
open Perturb
variable {f : α → Family e μ} {s : β → Finset γ} {δ : β → γ → ℝ}

/-- The fixed-coefficient system is recorded by its values on the given
vector. Any extra structure needed to solve the equations may be kept
throughout the descent. -/
theorem perturb_scaled {E : β → Family e μ} {R : β → γ → Family e μ}
    (solve : ∀ h, 0 ≤ h → (∀ i, High (Square μ) ν (atHeight h (E i))) → Good ν (A h f))
    (error : ∀ i j, j ∈ s i → ∀ h, Good ν (A h f) → High (Square μ) ν (atHeight h (R i j)))
    (gap : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, j ∈ s i → ε ≤ δ i j)
    (res : ∀ i, High (Square μ) ν (E i + ∑ j ∈ s i, atHeight (δ i j) (R i j)))
    (start : ∃ h, Good ν (A h f)) : Good ν f := by
  obtain ⟨ε,he,le⟩ := gap
  have step (h : ℝ) (hh : 0 ≤ h) (good : Good ν (A (h+ε) f)) : Good ν (A h f) := by
    refine solve h hh fun i => ?_
    have hr := (res i).atHeight hh
    rw [atHeight_add,atHeight_sum] at hr
    have err : High (Square μ) ν
        (∑ j ∈ s i, atHeight h (atHeight (δ i j) (R i j))) := by
      refine High.sum (squareCosts μ) _ fun j hj => ?_
      rw [atHeight_comp]
      exact (error i j hj _ good).higher (add_le_add_right (le i j hj) h)
    simpa only [add_sub_cancel_right] using hr.sub (squareCosts μ) err
  have hz : Good ν (A 0 f) :=
    descend he (fun {_ _} h k i => (k i).higher h) step start
  intro i
  simpa only [A,atHeight_id] using hz i

/-- Finite-order perturbations of a constant system. The error operators
need only preserve the high estimate under common rescaling. -/
theorem perturb (L₀ : (α → Family e μ) → β → Family e μ)
    (R : β → γ → (α → Family e μ) → Family e μ)
    (solve : ∀ h, 0 ≤ h → (∀ i, High (Square μ) ν (L₀ (A h f) i)) → Good ν (A h f))
    (scale : ∀ h i, L₀ (A h f) i = atHeight h (L₀ f i))
    (error : ∀ i j, j ∈ s i → ∀ h, Good ν (A h f) → High (Square μ) ν (atHeight h (R i j f)))
    (gap : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, j ∈ s i → ε ≤ δ i j)
    (res : ∀ i, High (Square μ) ν (L₀ f i + ∑ j ∈ s i, atHeight (δ i j) (R i j f)))
    (start : ∃ h, Good ν (A h f)) : Good ν f := by
  refine perturb_scaled (E := L₀ f) (R := fun i j => R i j f) ?_ error gap res start
  exact fun h hh t => solve h hh fun i => (scale h i).symm ▸ t i

end QINilpotent.PaperI.Estimates
