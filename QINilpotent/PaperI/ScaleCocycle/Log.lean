module

public import QINilpotent.PaperI.ScaleMoments.Two
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! A logarithmic cocycle with finite endpoint moments. Null sets may depend on the pair of endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

structure Cocycle (μ : Measure Ω) (G : Type*) [Group G] (d : ExpChart H M) where
  b : G → Ω → M
  shift : G → Ω → Ω
  mp : ∀ g, MeasurePreserving (shift g) μ μ
  moments : ∀ g, HasMoments μ (b g)
  rule : ∀ g k, b (g*k) =ᵐ[μ] fun ω => d.product (b g ω,b k (shift g ω))

namespace Cocycle
variable (F : Cocycle μ G d)

theorem reduce (g k : G) : (fun ω => F.b k (F.shift g ω)) =ᵐ[μ]
    fun ω => d.product (-F.b g ω,F.b (g*k) ω) := by
  filter_upwards [F.rule g k] with ω h
  rw [h]
  simp only [ExpChart.product,d.neg,d.exp.apply_symm_apply,inv_mul_cancel_left,
    d.exp.symm_apply_apply]

theorem one : F.b 1 =ᵐ[μ] (fun _ => 0) := by
  have hh := F.reduce 1 1
  have eq : (fun ω => F.b 1 (F.shift 1 ω)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hh] with ω h
    rw [h,one_mul]
    apply d.exp.injective
    simp [ExpChart.product,d.neg,d.zero]
  have z : lpNorm (F.b 1) 1 μ = 0 := by
    rw [← lp_shift 1 (F.moments 1) (F.mp 1),lp_ae _ eq]
    change lpNorm (0 : Ω → M) 1 μ = 0
    simp
  have h := F.moments 1 1 (by simp)
  have he := (ENNReal.toReal_eq_zero_iff _).mp z
  exact (eLpNorm_eq_zero_iff (p := 1) (by simp)).mp
    (he.resolve_right h.eLpNorm_ne_top)

end Cocycle

end QINilpotent.PaperI.Scaling
