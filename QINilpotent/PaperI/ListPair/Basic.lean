module

public import QINilpotent.PaperI.EstimateTests.High
public import QINilpotent.PaperI.MarkRows.Values

/-! The Hilbert-valued distribution defined by an increment on a list. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (ν : Measure G) [IsFiniteMeasureOnCompacts ν]

theorem pair_int (f : G → Hilbert μ) (hf : Continuous f) (φ : Kernel e) :
    Integrable (fun g => φ.val g • f g) ν :=
  ((test_cont φ).smul hf).integrable_of_hasCompactSupport (test_compact φ).smul_right

noncomputable def pair (f : G → Hilbert μ) (hf : Continuous f) :
    Kernel e →ₗ[ℝ] Hilbert μ where
  toFun φ := ∫ g, φ.val g • f g ∂ν
  map_add' φ ψ :=
    (integral_congr_ae (ae_of_all _ fun g => add_smul (φ.val g) (ψ.val g) (f g))).trans
      (integral_add (pair_int ν f hf φ) (pair_int ν f hf ψ))
  map_smul' c φ :=
    (integral_congr_ae (ae_of_all _ fun g => mul_smul c (φ.val g) (f g))).trans
      (integral_smul c _)

theorem pair_apply (f : G → Hilbert μ) (hf : Continuous f) (φ : Kernel e) :
    pair ν f hf φ = ∫ g, φ.val g • f g ∂ν := rfl

end QINilpotent.PaperI.Transfer
