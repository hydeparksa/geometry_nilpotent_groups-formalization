module

public import QINilpotent.PaperI.ExampleLaw.Data

/-! The left frame at the identity is the velocity in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Family
variable {T : System μ} (P : Family T)

theorem jet_bound (a : V) : ∃ C : ℝ, ∀ ω, ‖P.B ω 1 a‖ ≤ C := by
  obtain ⟨b,_,h⟩ := P.jets 0
  exact ⟨b*‖a‖,fun ω => ((P.B ω 1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h ω 1) (norm_nonneg _))⟩

theorem jet_moments (a : V) : PolyMoments μ (fun ω => P.B ω 1 a) := by
  obtain ⟨b,h⟩ := P.jet_bound a
  exact PolyMoments.of_bound (P.jet_meas _).aestronglyMeasurable b (ae_of_all _ h)

theorem slope_bound (a : V) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ ω, ‖t⁻¹ • P.log (e.exp (t • a)) ω‖ ≤ C := by
  let c := P.K*‖a‖
  have hp := zero_le_one.trans P.unit
  have hc : 0 ≤ c := mul_nonneg hp (norm_nonneg _)
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ < 1 :=
    (continuous_norm.continuousWithinAt.eventually (gt_mem_nhds (by simp)))
  refine ⟨2*c+5*c^2,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  intro ω
  have hh : length e (P.u ω (e.exp (t • a))) ≤ ‖t‖ * c := by
    refine (P.upper _ _).trans ((mul_le_mul_of_nonneg_left (length_log e _) hp).trans_eq ?_)
    rw [e.exp.symm_apply_apply,norm_smul]
    exact mul_left_comm _ _ _
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht')]
  refine (log_bound (mul_nonneg (norm_nonneg _) hc) hh).trans ?_
  nlinarith [mul_nonneg (show 0 ≤ ‖t‖ - ‖t‖^2 by nlinarith [norm_nonneg t]) (sq_nonneg c)]

theorem rate (a : V) : Rate μ (fun t => P.log (e.exp (t • a))) (fun _ => 0)
    (fun ω => P.B ω 1 a) := by
  refine ⟨ae_of_all _ (fun ω => ?_),.const _,?_⟩
  · rw [zero_smul,e.zero,P.log_zero]
  · simp only [sub_zero]
    exact dominated (fun t => ((P.log_meas _).const_smul t⁻¹).aestronglyMeasurable)
      (P.jet_meas _).aestronglyMeasurable (P.slope_bound a) (P.jet_bound a) (P.slope a)

theorem exists_velocity :
    ∃ θ : V →ₗ[ℝ] Values V (Hilbert μ), ∀ a, Realises (θ a) (fun ω => P.B ω 1 a) := by
  obtain ⟨θ,hθ,_⟩ := fields (fun a => (P.jet_moments a).all)
    (fun a b => ae_of_all _ fun ω => map_add (P.B ω 1) a b)
    (fun t a => ae_of_all _ fun ω => map_smul (P.B ω 1) t a)
  exact ⟨θ,hθ⟩

noncomputable def θ := P.exists_velocity.choose

theorem realises (a : V) : Realises (P.θ a) (fun ω => P.B ω 1 a) :=
  P.exists_velocity.choose_spec a

theorem velocity : P.F.Velocity e P.θ := fun a =>
  (P.rate a).congr (fun _ => ae_eq_refl _) (ae_eq_refl _) ((P.realises a).unique (rep_real _))

end Family


end QINilpotent.PaperI.Examples.Heis
