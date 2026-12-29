module

public import QINilpotent.PaperI.EstimatePotential.Real
public import QINilpotent.PaperI.EstimateRockland.Grading
public import QINilpotent.PaperI.AreaWeak.Decay

/-! Logarithmic change of variables for the pairings on a list.
Only the potential at the initial scale is used to choose the realisation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential
open Mark Areas

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ]
    (A : GradedScale e) {q : ℝ} (hq : 1 < q) (J : ℝ)
    {f : G → Hilbert μ} (hf : Continuous f)

noncomputable def profile (q : ℝ) (hf : Continuous f) : Family e μ :=
  fun n => Transfer.pair ρ (f ∘ A.hom (q^n)) (hf.comp (A.hom_continuous _))

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [IsAddHaarMeasure (ρ.map e.exp.symm)]
    {C : ℝ} {b : ℕ}

include hq in
theorem profile_apply (n : ℕ) (φ : Kernel e) :
    profile ρ A q hf n φ =
    ∫ x, A.push (pow_pos (zero_lt_one.trans hq) n) (asSchwartz φ) x • f (e.exp x)
      ∂(ρ.map e.exp.symm) := by
  rw [A.integral_push (ρ.map e.exp.symm) _ _ (fun x => f (e.exp x)),profile,Transfer.pair_apply]
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have ct : Continuous (fun x => asSchwartz φ x • f (e.exp (A.act (q^n) x))) :=
    (asSchwartz φ).continuous.smul
      (hf.comp (e.exp.continuous.comp (A.act (q^n)).continuous))
  rw [integral_map e.exp.symm.measurable.aemeasurable ct.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  dsimp only [Function.comp_apply]
  rw [e.exp.symm_apply_apply,A.hom_exp]
  rfl

theorem realised (bound : ∀ x, ‖f (e.exp x)‖ ≤ C * (1+‖x‖)^b) :
    ∃ w : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ,
      Realised (atHeight J (profile ρ A q hf)) (scaled A hq ((2:ℝ)^J) w) ∧
        ∀ᵐ ω ∂μ, Heat.OrderAt (b+(ρ.map e.exp.symm).integrablePower) (w ω) := by
  obtain ⟨w,hw,bo⟩ := realise (ρ.map e.exp.symm) e (hf.comp e.exp.continuous) bound
  refine ⟨w,fun n φ => ?_,bo⟩
  rw [atHeight_apply,profile_apply ρ A hq hf n φ]
  let ψ := A.push (pow_pos (zero_lt_one.trans hq) n) (asSchwartz φ)
  let v := ∫ x, ψ x • f (e.exp x) ∂(ρ.map e.exp.symm)
  filter_upwards [hw ψ,Lp.coeFn_smul ((2^n:ℝ)^J)⁻¹ v] with ω ho hs
  rw [scaled_apply,← Real.rpow_mul_natCast (by norm_num),mul_comm J,
    Real.rpow_natCast_mul (by norm_num)]
  exact hs.trans (congrArg (fun t => ((2^n:ℝ)^J)⁻¹ * t) ho.symm)

theorem exactProfile (bound : ∀ x, ‖f (e.exp x)‖ ≤ C * (1+‖x‖)^b) :
    ∃ W : Raw L Ω, ExactScale A hq ((2:ℝ)^J) W ∧ FixedOrder μ W ∧
      Realised (atHeight J (profile ρ A q hf)) W := by
  obtain ⟨w,hw,bo⟩ := realised ρ A hq J hf bound
  have p : 0 < (2:ℝ)^J := by positivity
  exact ⟨_,scaled_exact A hq p w,scaled_order A hq p bo,hw⟩

end Potential

end QINilpotent.PaperI.Estimates
