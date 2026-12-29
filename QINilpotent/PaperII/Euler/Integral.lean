module

public import QINilpotent.PaperII.Euler.Action

/-! Average the determinant term by term. A single fixed vector
annihilates the determinant for the group element in question. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C]
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

namespace LinearAction

variable (A : LinearAction C L)

noncomputable def eulerIntegral (μ : Measure C) : ℝ :=
  ∫ k, (1-A.act k).det ∂μ

theorem integral : A.eulerIntegral μ = ∑ n ∈ Finset.range (finrank ℝ L+1), (-1:ℝ)^n *
    (finrank ℝ (A.chains n).fixed : ℝ) := by
  let f := fun n k => (-1:ℝ)^n * LinearMap.trace ℝ _ ((A.chains n).act k)
  have hi : ∀ n, Integrable (f n) μ :=
    fun n => ((A.chains n).trace_integrable μ).const_mul _
  unfold eulerIntegral
  simp only [det_chain]
  refine (integral_finsetSum _ (fun n _ => hi n)).trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [f]
  rw [integral_const_mul,CompactAction.trace]

omit [IsTopologicalGroup C] [BorelSpace C] [CompactSpace C] [IsHaarMeasure μ]
    [IsProbabilityMeasure μ] in
theorem vanishes (h : ∀ k, ∃ v : L, v ≠ 0 ∧ A.act k v = v) :
    A.eulerIntegral μ = 0 := by
  have he : ∀ k, (1-A.act k).det = 0 := by
    intro k
    obtain ⟨v,hv,hk⟩ := h k
    change LinearMap.det (1 - (A.act k).toLinearMap) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have hm : v ∈ LinearMap.ker (1 - (A.act k).toLinearMap) :=
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr hk.symm)
    rw [hker] at hm
    exact hv hm
  simp [eulerIntegral,he]

end LinearAction

end QINilpotent.PaperII.Euler
