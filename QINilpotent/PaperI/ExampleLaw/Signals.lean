module

public import QINilpotent.PaperI.ExampleLaw.System

/-! Representatives for the bounded functions on a sample space, and their scalar products. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


structure Signal (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C

noncomputable def scalar (μ : Measure Ω) (f : Ω → ℝ) : Hilbert μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp _ else 0

variable {f g : Ω → ℝ}

theorem Signal.all (h : Signal f) (μ : Measure Ω) [IsProbabilityMeasure μ] : HasMoments μ f := by
  obtain ⟨C,hC⟩ := h.bounded
  exact (PolyMoments.of_bound h.measurable.aestronglyMeasurable C (ae_of_all _ hC)).all

theorem Signal.rep (h : Signal f) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ⇑(scalar μ f) =ᵐ[μ] f := by
  rw [scalar,dite_eq_left (h.all μ 2 (by simp))]
  exact MemLp.coeFn_toLp _

theorem Signal.integrable (h : Signal f) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable f μ := memLp_one_iff_integrable.mp (h.all μ 1 (by simp))

theorem Signal.mul (h : Signal f) (k : Signal g) : Signal (fun ω => f ω*g ω) := by
  obtain ⟨a,ha⟩ := h.bounded
  obtain ⟨b,hb⟩ := k.bounded
  refine ⟨h.measurable.mul k.measurable,max 0 a * b,fun ω => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((ha ω).trans (le_max_right _ _)) (hb ω) (norm_nonneg _) (le_max_left _ _)

omit [IsProbabilityMeasure μ] in
theorem scalar_inner {u v : Hilbert μ} (h : ⇑u =ᵐ[μ] f) (k : ⇑v =ᵐ[μ] g) :
    ⟪u,v⟫ = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,k] with ω hf hg
  rw [hf,hg,Real.inner_apply,mul_comm]

theorem Signal.inner (h : Signal f) (k : Signal g) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ⟪scalar μ f,scalar μ g⟫ = ∫ ω, f ω * g ω ∂μ :=
  scalar_inner (h.rep _) (k.rep _)

theorem scalar_norm {u : Hilbert μ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ c) :
    ‖u‖ ≤ c := by
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hc h

theorem Signal.norm (h : Signal f) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 ≤ c) (b : ∀ ω, ‖f ω‖ ≤ c) : ‖scalar μ f‖ ≤ c := by
  refine scalar_norm hc ?_
  filter_upwards [h.rep μ] with ω hω
  rw [hω]
  exact b ω


end QINilpotent.PaperI.Examples.Heis
