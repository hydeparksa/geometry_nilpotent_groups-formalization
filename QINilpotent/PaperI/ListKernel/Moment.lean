module

public import QINilpotent.PaperI.ListKernel.Action
public import QINilpotent.PaperI.RowCosts.Moment

/-! A uniform moment bound is preserved by averaging over a set of finite measure. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] {ν : Measure α}
    {s : Set α} {u : α → Hilbert μ} {p : ℝ≥0∞} {C : ℝ}

theorem set_moment (hs : MeasurableSet s) (hv : ν s ≠ ∞)
    (hi : IntegrableOn u s ν) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (m : ∀ a ∈ s, MemLp (u a) p μ) (b : ∀ a ∈ s, size p (u a) ≤ C) :
    MemLp (∫ a in s, u a ∂ν : Hilbert μ) p μ ∧
    size p (∫ a in s, u a ∂ν) ≤ ν.real s * C := by
  by_cases hn : ν s = 0
  · rw [Measure.restrict_eq_zero.mpr hn,integral_zero_measure,zero p]
    exact ⟨(memLp_congr_ae (Lp.coeFn_zero _ _ _)).mpr MemLp.zero,
      mul_nonneg measureReal_nonneg hC⟩
  have e := (level_convex hp).set_average_mem level_closed hn hv
    ((ae_restrict_mem hs).mono fun a ha => (mem_level (m a ha)).trans
      (ENNReal.ofReal_le_ofReal (b a ha))) hi
  rw [setAverage_eq] at e
  have ne : ν.real s ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hn,hv⟩
  let z := (ν.real s)⁻¹ • ∫ a in s, u a ∂ν
  have eq : ν.real s • z = ∫ a in s, u a ∂ν := smul_inv_smul₀ ne _
  rw [← eq,size_smul,abs_of_nonneg measureReal_nonneg]
  exact ⟨(memLp_congr_ae (Lp.coeFn_smul _ _)).mpr ((level_finite e).const_smul _),
    mul_le_mul_of_nonneg_left (level_le e hC) measureReal_nonneg⟩

theorem integral_moment (hs : MeasurableSet s) (hv : ν s ≠ ∞)
    (hi : Integrable u ν) (out : ∀ a ∉ s, u a = 0) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (m : ∀ a ∈ s, MemLp (u a) p μ) (b : ∀ a ∈ s, size p (u a) ≤ C) :
    MemLp (∫ a, u a ∂ν : Hilbert μ) p μ ∧ size p (∫ a, u a ∂ν) ≤ ν.real s * C := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out]
  exact set_moment hs hv hi.integrableOn hp hC m b

theorem integral_all (hs : MeasurableSet s) (hv : ν s ≠ ∞)
    (hi : Integrable u ν) (out : ∀ a ∉ s, u a = 0)
    (m : ∀ a ∈ s, All (u a)) (b : ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ s, size p (u a) ≤ C) :
    HasMoments μ (∫ a, u a ∂ν : Hilbert μ) := by
  apply all_of_large
  intro p hp ht
  obtain ⟨C,hC,e⟩ := b p hp ht
  exact (integral_moment hs hv hi out (le_trans (by norm_num) hp) hC
    (fun a ha => m a ha p ht) e).1

end QINilpotent.PaperI.Transfer
