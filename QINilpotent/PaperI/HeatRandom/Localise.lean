module

public import QINilpotent.PaperI.EstimateFR.Inversion

/-! A weakly measurable family of functionals with an almost surely finite common bound can be rescaled into L². No moment or measurability assumption on the random bound is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap
open Heat

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

namespace Localise

theorem cover {S U : Set Ω} (h : NullMeasurableSet U μ) (k : S ⊆ U) :
    ∀ᵐ o ∂μ, o ∈ toMeasurable μ S → o ∈ U := by
  have t : μ (toMeasurable μ S ∩ (toMeasurable μ U)ᶜ) = 0 := by
    rw [measure_toMeasurable_inter (measurableSet_toMeasurable _ _).compl
      (measure_ne_top μ S),disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left
        (k.trans (subset_toMeasurable μ U))),measure_empty]
  have e : ∀ᵐ o ∂μ, o ∉ toMeasurable μ S ∩ (toMeasurable μ U)ᶜ := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using t
  filter_upwards [e,h.toMeasurable_ae_eq] with o p q
  exact fun a => q.mp (Classical.byContradiction fun b => p ⟨a,b⟩)

theorem weight {I : Type*} (f : I → Ω → ℝ) (size : I → ℝ)
    (nonneg : ∀ i, 0 ≤ size i) (meas : ∀ i, AEMeasurable (f i) μ)
    (bound : ∀ᵐ o ∂μ, ∃ k : ℕ, ∀ i, |f i o| ≤ (k:ℝ) * size i) :
    ∃ r : Ω → ℝ, (∀ o, 0 < r o) ∧ ∀ i, MemLp (fun o => r o * f i o) 2 μ := by
  classical
  let S := fun k : ℕ => {o | ∀ i, |f i o| ≤ (k:ℝ) * size i}
  let U := fun k => toMeasurable μ (S k)
  let p := fun o k => o ∈ U k ∪ (⋃ j, U j)ᶜ
  have exists_k (o : Ω) : ∃ k, p o k := by
    by_cases h : o ∈ ⋃ j, U j
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact ⟨k,Or.inl hk⟩
    exact ⟨0,Or.inr h⟩
  let N := fun o => Nat.find (exists_k o)
  have m (k) : MeasurableSet (U k) := measurableSet_toMeasurable _ _
  have n : Measurable N := measurable_find exists_k
    (fun k => (m k).union (MeasurableSet.iUnion m).compl)
  let r := fun o => ((N o:ℝ)+1)⁻¹
  have mr : Measurable r := ((measurable_of_countable (fun k : ℕ => ((k:ℝ)+1)⁻¹)).comp n)
  have pos (o) : 0 < r o := by unfold r; positivity
  refine ⟨r,pos,fun i => MemLp.of_bound
    ((mr.aemeasurable.mul (meas i)).aestronglyMeasurable) (size i) ?_⟩
  have q (k : ℕ) : ∀ᵐ o ∂μ, o ∈ U k → |f i o| ≤ (k:ℝ) * size i :=
    cover (S := S k) (U := {o | |f i o| ≤ (k:ℝ)*size i})
      (nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable (meas i))
        aemeasurable_const) (fun _ a => a i)
  filter_upwards [bound,ae_all_iff.mpr q] with o ho b
  obtain ⟨k,hk⟩ := ho
  have u : o ∈ U (N o) :=
    (Nat.find_spec (exists_k o)).resolve_right fun h =>
      h (mem_iUnion.mpr ⟨k,subset_toMeasurable μ (S k) hk⟩)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pos o)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < (N o:ℝ)+1)).mpr
  exact (b _ u).trans (mul_le_mul_of_nonneg_right (by simp) (nonneg i))

end Localise

end QINilpotent.PaperI.Estimates
