module

public import QINilpotent.PaperI.ExampleLaw.System

/-! Passing from actual sample maps to the logarithmic cocycle, with joint measurability and uniform bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Family
variable {T : System μ} (P : Family T)

noncomputable def log (g : H) (ω : Ω) : V := e.exp.symm (P.u ω g)

theorem log_meas (g : H) : Measurable (P.log g) :=
  e.exp.symm.continuous.measurable.comp (P.measurable g)

theorem log_zero (ω : Ω) : P.log 1 ω = 0 := by
  rw [log,P.based,e.exp.symm_apply_eq]
  exact e.zero.symm

theorem upper (g : H) (ω : Ω) : length e (P.u ω g) ≤ P.K * length e g := by
  simpa only [P.based,inv_one,one_mul] using (P.bi ω).upper 1 g

theorem bound (g : H) (ω : Ω) :
    ‖P.log g ω‖ ≤ 2*(P.K*length e g)+5*(P.K*length e g)^2 :=
  log_bound (mul_nonneg (zero_le_one.trans P.unit) (nonneg e g)) (P.upper g ω)

theorem moments (g : H) : PolyMoments μ (P.log g) :=
  PolyMoments.of_bound (P.log_meas g).aestronglyMeasurable _ (ae_of_all _ (P.bound g))

noncomputable def F : Cocycle μ H e where
  b := P.log
  shift := T.shift
  mp := T.mp
  moments g := (P.moments g).all
  rule g h := ae_of_all _ fun ω => by
    simp only [log,ExpChart.product,e.exp.apply_symm_apply,P.rule]

theorem acts : P.F.Acts T.S := T.acts

theorem map (ω : Ω) : P.F.map ω = P.u ω := funext fun _ => e.exp.apply_symm_apply _

theorem joint : P.F.Joint := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := P.log)
    (fun ω => e.exp.symm.continuous.comp (P.frame ω).smooth.cont) P.log_meas
  unfold Cocycle.Joint
  convert h using 1
  · exact BorelSpace.measurable_eq.symm
  rfl

theorem bounded : P.F.LocallyBounded := by
  obtain ⟨Q⟩ := split_exists C
  exact P.F.bounds Q e P.joint

theorem slope (x : V) (ω : Ω) :
    Tendsto (fun t : ℝ => t⁻¹ • P.log (e.exp (t • x)) ω) (𝓝[≠] 0) (𝓝 (P.B ω 1 x)) := by
  have h := (P.frame ω).line x 0
  unfold Speed at h
  simp only [zero_smul,e.zero,P.based,inv_one,one_mul] at h
  simpa only [log,zero_add,zero_smul,e.zero,P.based,
    e.exp.symm_apply_eq.mpr e.zero.symm,sub_zero] using h.tendsto_slope_zero

theorem jet_meas (x : V) : Measurable (fun ω => P.B ω 1 x) := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  exact measurable_of_tendsto_metrizable
    (f := fun i ω => (t i)⁻¹ • P.log (e.exp (t i • x)) ω)
    (fun i => (P.log_meas (e.exp (t i • x))).const_smul (t i)⁻¹)
    (tendsto_pi_nhds.mpr fun ω => (P.slope x ω).comp ht)

end Family


end QINilpotent.PaperI.Examples.Heis
