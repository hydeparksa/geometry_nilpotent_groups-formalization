module

public import QINilpotent.PaperI.WordRates.Polynomial

/-! The two endpoint values of a stationary gauge preserve the compact bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω A R M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group A] [TopologicalSpace A] [Group R] [TopologicalSpace R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {F : Cocycle μ A d}

theorem OnCompacts.adjust [IsTopologicalGroup R] {c : ℕ} {D : CentralFiltration d c}
    (Q : Split D) (h : OnCompacts μ F.b) {b : Ω → M} (hb : PolyMoments μ b) :
    OnCompacts μ (F.adjust b) := by
  intro B hB
  have t := stationary_bound hb (fun _ : B => 0)
  have s := t.shift (σ := fun g => F.shift g.val) (fun _ => F.mp _)
  exact uniform_polynomial (t.prod ((h B hB).prod s)) (change_poly Q)

theorem OnCompacts.of_bounded
    (h : ∀ B : Set A, IsCompact B → ∃ S : Set M, IsCompact S ∧
      ∀ g ∈ B, ∀ᵐ ω ∂μ, F.b g ω ∈ S) :
    OnCompacts μ F.b := by
  intro B hB l
  obtain ⟨S,hS,b⟩ := h B hB
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn l.continuous_of_finiteDimensional.continuousOn
  refine ⟨fun g => (F.moments _).linear l,_,.const _ (abs_nonneg C),fun g _ _ _ p _ _ => ?_⟩
  have ht := eLpNorm_le_of_ae_bound (p := p) (C := |C|) ((F.moments g.val).linear l).meas
    ((b _ g.property).mono fun _ he => (hC _ he).trans (le_abs_self _))
  rw [measure_univ,ENNReal.one_rpow,one_mul] at ht
  have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [toReal_eLpNorm,ENNReal.toReal_ofReal (abs_nonneg _)] at t
  rwa [Real.rpow_zero,mul_one]

end QINilpotent.PaperI.Geometry
