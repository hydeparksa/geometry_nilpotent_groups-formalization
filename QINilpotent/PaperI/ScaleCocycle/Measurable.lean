module

public import QINilpotent.PaperI.ScaleCocycle.Log

/-! For a jointly measurable logarithm the norms of its sections are Borel functions. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

namespace Cocycle
variable (F : Cocycle μ G d)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ M]
    [TopologicalSpace G] [IsTopologicalGroup G] {p : ℝ≥0∞}

def Joint : Prop :=
  let _ := borel G
  let _ := borel M
  Measurable (Function.uncurry F.b)

omit [FiniteDimensional ℝ M] [IsTopologicalGroup G] in
theorem norm_measurable (j : F.Joint) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    let _ := borel G
    Measurable (fun g => lpNorm (F.b g) p μ) := by
  let _ := borel G
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hb : Measurable (Function.uncurry F.b) := j
  have hh : Measurable (fun u : G × Ω => ‖F.b u.1 u.2‖ₑ ^ p.toReal) :=
    hb.eNorm.pow_const _
  have ha := hh.lintegral_prod_right' (ν := μ)
  have he (g : G) : lpNorm (F.b g) p μ =
      ((∫⁻ ω, ‖F.b g ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)).toReal := by
    rw [← toReal_eLpNorm,eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ne_of_gt (one_pos.trans_le hp)) ht (F.moments g).meas]
  simp only [he]
  exact (ha.pow_const _).ennreal_toReal

end Cocycle

end QINilpotent.PaperI.Scaling
