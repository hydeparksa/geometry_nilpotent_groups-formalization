module

public import QINilpotent.PaperI.HullMeasure.Restrict

/-! Existence of an ergodic law on any compact metrizable nilpotent hull. Apply the zero-one law to a fixed function at its own mean. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]

namespace Motion
variable (T : Motion G Ω)

omit [BorelSpace Ω] [TopologicalSpace Ω] in
theorem agree_of_integrals {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (le : f ≤ᵐ[μ] g) (eq : ∫ x, f x ∂μ = ∫ x, g x ∂μ) :
    f =ᵐ[μ] g := by
  have pos : 0 ≤ᵐ[μ] g - f := le.mono fun _ h => sub_nonneg.mpr h
  have he : g - f =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae pos (hg.sub hf)).mp
    simp only [Pi.sub_apply,integral_sub hg hf,eq,sub_self]
  exact he.mono fun _ h => (sub_eq_zero.mp h).symm

variable [CompactSpace Ω]

theorem extreme_ergodic {ν : ProbabilityMeasure Ω} (hν : ν ∈ T.laws ⊤)
    (extreme : ∀ ρ σ, T.Mixture ν ρ σ → ν = ρ) : T.Ergodic ν := by
  intro u hu
  let μ := (ν : Measure Ω)
  let c := ∫ x, u x ∂μ
  let A := {x | c ≤ u x}
  have hs : MeasurableSet A :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable u).measurable
  have inv (g : G) : T.act g ⁻¹' A =ᵐ[μ] A := by
    filter_upwards [hu g] with x hx
    change (c ≤ u (T.act g x)) ↔ (c ≤ u x)
    rw [show u (T.act g x) = u x from hx.symm]
  have hf : Integrable u μ := (Lp.memLp u).integrable (by norm_num)
  have hc : (∫ x, u x ∂μ) = ∫ _ : Ω, c ∂μ := by simp [μ,c]
  have equal : ⇑u =ᵐ[μ] fun _ => c := by
    rcases T.dichotomy ν hν extreme hs inv with h|h
    · have hnot : ∀ᵐ x ∂μ, x ∉ A := by
        rw [ae_iff]
        simpa [not_not] using h
      exact agree_of_integrals hf (integrable_const c)
        (hnot.mono fun _ hx => (lt_of_not_ge hx).le) hc
    · exact (agree_of_integrals (integrable_const c) hf
        (show ∀ᵐ x ∂μ, x ∈ A from ae_iff.mpr h) hc.symm).symm
  refine ⟨c,Lp.ext ?_⟩
  apply equal.trans
  apply EventuallyEq.trans _ (Lp.coeFn_smul c (ones μ)).symm
  filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with x hx
  change c = c * Lp.const 2 μ (1:ℝ) x
  rw [hx,Function.const_apply,mul_one]

variable [T2Space Ω] [SecondCountableTopology Ω]

theorem ergodic_probability [Nonempty Ω] [Group.IsNilpotent G] :
    ∃ (μ : Measure Ω) (_ : IsProbabilityMeasure μ), T.Invariant μ ∧ T.Ergodic μ := by
  obtain ⟨ν,hν,m⟩ := T.extreme T.invariant_probability
  exact ⟨ν,inferInstance,(T.mem_top ν).mp hν,T.extreme_ergodic hν m⟩

end Motion

end QINilpotent.PaperI.Hull
