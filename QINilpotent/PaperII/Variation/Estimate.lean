module

public import QINilpotent.PaperII.Variation.Cost

/-! First variation estimate red:variation, before the choice of
target translation. The radius in the energy and the radius in the
displacement estimate can be enlarged independently. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → G} {k : G → L}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]

open Energy

theorem red_variation (ζ : Kernel e) (hζ : tsupport ζ.val ⊆ ball (1 : G) 2)
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P) (hs : Stationary e i P)
    {R : ℝ} (hr : 2 ≤ R) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U, 2 ≤ U → ∀ F : G → G, LocallyLipschitz F →
      (∀ y ∈ closedBall (1 : G) R, ‖Stratified.displacement e F y‖ ≤ S) →
      ‖linearTerm μ ζ P (Stratified.displacement e F)‖ ≤
        C * (Real.sqrt (logMass μ e F R) * Real.sqrt (energy H μ F U)) := by
  let I := {F : G → G // LocallyLipschitz F ∧
    ∀ y ∈ closedBall (1 : G) R, ‖Stratified.displacement e F y‖ ≤ S}
  let u := fun j : I => distribution μ e (ball (1 : G) 2)
    (H.displacement_local j.property.1).continuous
  let w := fun j : I => Real.sqrt (logMass μ e j.val R) * Real.sqrt (energy H μ j.val 2)
  have contact : ApproxContact H w u := by
    intro η v
    obtain ⟨C,hc,h⟩ := tested_bound H μ S η v
    let z := fun j : I => ∫ x, η.val x • Energy.gradient H j.val x v ∂μ
    refine ⟨fun j => i (z j),C,hc,fun j => mem_first_stratum e i (z j),fun j => ?_⟩
    exact (congrArg (‖·‖) (tested_error H μ j.property.1 η v)).le.trans
      (h R 2 hr le_rfl _ j.property.1 j.property.2)
  obtain ⟨C,hc,h⟩ := contact.estimate H ⟨ζ.val,test_smooth ζ,test_compact ζ,hζ⟩ hp hs
  refine ⟨C,hc,fun U hU F hf k => ?_⟩
  rw [linear_term H μ (H.displacement_local hf).continuous ζ hζ]
  refine (h ⟨F,hf,k⟩).trans ?_
  change C * (Real.sqrt (logMass μ e F R) * Real.sqrt (energy H μ F 2)) ≤ _
  gcongr
  exact energy_mono H μ hf hU

theorem variation_young {C ε W E : ℝ} (hw : 0 ≤ W) (he : 0 ≤ E) (hε : 0 < ε) :
    C * (Real.sqrt W * Real.sqrt E) ≤ ε * E + C^2 / (4*ε) * W := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have q := sq_nonneg (C * Real.sqrt W - 2*ε*Real.sqrt E)
  rw [sub_sq,mul_pow,Real.sq_sqrt hw,mul_pow,Real.sq_sqrt he] at q
  linarith

end QINilpotent.PaperII.Variation
