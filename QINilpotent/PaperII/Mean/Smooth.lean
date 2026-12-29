module

public import QINilpotent.PaperII.Mean.Weight
public import QINilpotent.Common.Profile

/-! Smooth dependence on position and logarithmic scale. The continuous
data in the integral are the two logarithms of y and F(y). Each step
of the finite iteration is smooth, even for merely continuous F. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier
open CentralFiltration

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

noncomputable def core (D : Dilations G) (z : ((ℝ × L) × L) × L × L) : L :=
  φ.chartWeight D (z.1.1,z.2.1) • (z.1.2 + e.product (-z.1.2,z.2.2))

omit [BorelSpace G] [IsHaarMeasure μ] in
include H in
theorem smooth_core : ContDiff ℝ ∞ (φ.core D) :=
  ((φ.smooth_weight H).comp (contDiff_fst.fst.prodMk contDiff_snd.fst)).smul
    (contDiff_fst.snd.add (H.smooth.comp (contDiff_fst.snd.neg.prodMk contDiff_snd.snd)))

def data (e : ExpChart G L) (F : G → G) (y : G) := (e.exp.symm y,e.exp.symm (F y))

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_data (e : ExpChart G L) (hf : Continuous F) :
    Continuous (data e F) :=
  e.exp.symm.continuous.prodMk (e.exp.symm.continuous.comp hf)

noncomputable def step (D : Dilations G) (F : G → G) (z : (ℝ × L) × L) :=
  improve e μ (φ.weight D (Real.exp z.1.1) (e.exp z.1.2)) (e.exp.symm ∘ F) z.2

omit [BorelSpace G] [IsHaarMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem step_eq (D : Dilations G) (F : G → G) {z : (ℝ × L) × L} {K : Set G}
    (hs : ∀ y ∉ K, φ.weight D (Real.exp z.1.1) (e.exp z.1.2) y = 0) :
    φ.step D F z = ∫ y in K, φ.core D (z,data e F y) ∂μ := by
  simp only [core,chartWeight,data,e.exp.apply_symm_apply]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hs y hy,zero_smul]).symm

include H in
theorem smooth_step (hf : Continuous F) : ContDiff ℝ ∞ (φ.step D F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨K,hK,hs⟩ := φ.support_window H (isCompact_closedBall z.1 1)
  have sm := Profile.smooth_integral μ hK (continuous_data e hf) (φ.smooth_core H)
  refine sm.contDiffAt.congr_of_eventuallyEq ?_
  have h : ∀ᶠ p : (ℝ × L) × L in 𝓝 z, p.1 ∈ closedBall z.1 1 :=
    continuousAt_fst.eventually (closedBall_mem_nhds z.1 zero_lt_one)
  exact h.mono fun p hp => φ.step_eq D F (hs p.1 hp)

noncomputable def approximation (D : Dilations G) (F : G → G) (n : ℕ) (p : ℝ × L) : L :=
  logMean e μ (φ.weight D (Real.exp p.1) (e.exp p.2)) (e.exp.symm ∘ F) n

omit [BorelSpace G] [IsHaarMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem approximation_succ (D : Dilations G) (F : G → G) (n : ℕ) :
    φ.approximation D F (n+1) = fun p => φ.step D F (p,φ.approximation D F n p) := by
  funext p
  exact Function.iterate_succ_apply' _ _ _

include H in
theorem smooth_approximation (hf : Continuous F) (n : ℕ) :
    ContDiff ℝ ∞ (φ.approximation D F n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    rw [approximation_succ]
    exact (φ.smooth_step H hf).comp (contDiff_id.prodMk ih)

noncomputable def centred (F : G → G) (p : ℝ × L) : L :=
  e.exp.symm (φ.mean H F (Real.exp p.1) (e.exp p.2))

theorem centred_eq (hf : Continuous F) : φ.centred H F = φ.approximation D F c :=
  funext fun p => φ.log_mean H hf (Real.exp_pos _) (e.exp p.2)

theorem smooth_mean (hf : Continuous F) : ContDiff ℝ ∞ (φ.centred H F) :=
  (φ.centred_eq H hf).symm ▸ φ.smooth_approximation H hf c

end Mollifier
end QINilpotent.PaperII
