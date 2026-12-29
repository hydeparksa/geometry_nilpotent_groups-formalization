module

public import QINilpotent.PaperII.Paths.Centre

/-! The normalisation in red:zero, and the corresponding result for
red:decay with the energy on the right. One target translation
suffices in either case. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}
    {T a : ℝ}

noncomputable def logMass (μ : Measure G) (e : ExpChart G L) (F : G → G) (r : ℝ) :=
  ∫ x in ball (1 : G) r, ‖Stratified.displacement e F x‖^2 ∂μ

def Centred (μ : Measure G) (e : ExpChart G L) (F : G → G) (r S b : ℝ) : Prop :=
  (∀ x ∈ closedBall (1 : G) r, ‖Stratified.displacement e F x‖ ≤ S) ∧ logMass μ e F r ≤ b

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
include H in
theorem centred_bound (K : ℝ≥0) (r : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (B : G ≃ G), LipschitzWith K B → ∀ g ∈ ball (1 : G) 1,
      ∀ x ∈ closedBall (1 : G) r,
        ‖Stratified.displacement e (moved B (g * (B g)⁻¹) 1) x‖ ≤ S := by
  obtain ⟨S,hS,h⟩ := based_bound (D := D) e K (r+1)
  refine ⟨S,hS,fun B hf g hg x hx => ?_⟩
  have small : g⁻¹*x ∈ closedBall (1 : G) (r+1) := by
    rw [mem_closedBall,← dist_mul_left g,mul_inv_cancel_left,mul_one]
    rw [mem_ball,dist_comm] at hg
    exact (dist_triangle x 1 g).trans (add_le_add (mem_closedBall.mp hx) hg.le)
  have bd := h _ (rescale_lip D hf g zero_lt_one) (rescale_one D B g 1) _ small
  rw [← show g*(g⁻¹*x) = x from mul_inv_cancel_left _ _,centred_identity H]
  exact bd

omit [FiniteDimensional ℝ V] in
include H in
theorem centre_of_comparison (K : ℝ≥0) (r : ℝ) :
    ∃ S C : ℝ, 0 ≤ S ∧ 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B → ∀ d : ℝ,
      (∀ y ∈ closedBall (1 : G) (r+1),
        (∫ g in ball (1 : G) 1, ‖relativeLog e D B 1 g y‖^2 ∂μ) ≤ d) →
      ∃ z : G, Centred μ e (moved B z 1) r S (C*d) := by
  obtain ⟨S,hS,h⟩ := centred_bound H K r
  refine ⟨S,_,hS,mul_nonneg (inv_nonneg.mpr (measureReal_nonneg
    (μ := μ) (s := ball (1 : G) 1))) (measureReal_nonneg (μ := μ) (s := ball (1 : G) (r+1))),
    fun B hf d hd => ?_⟩
  obtain ⟨g,hg,b⟩ := good_centre (D := D) μ hf.continuous hd
  exact ⟨_,h B hf g hg,(centre_restrict H μ hf hg r).trans b⟩

theorem red_zero (K : ℝ≥0) (r : ℝ) :
    ∃ R S C : ℝ, 1 ≤ R ∧ 0 ≤ S ∧ 0 ≤ C ∧ ∀ U, R ≤ U → ∀ (B : G ≃ G),
      LipschitzWith K B → ∃ z : G,
        Centred μ e (moved B z 1) r S (C * oscillation H μ B 0 U) := by
  obtain ⟨T,M,hT,hM,c⟩ := compare_offset H μ K (r+1)
  obtain ⟨S,C,hS,hC,h⟩ := centre_of_comparison H μ K r
  refine ⟨1+T,S,C*M,by linarith,hS,mul_nonneg hC hM,fun U hU B hf => ?_⟩
  rw [mul_assoc]
  exact h B hf _ (c B hf _ _ hU)

theorem centre_energy (K : ℝ≥0) (r : ℝ) :
    ∃ R S C : ℝ, 1 ≤ R ∧ 0 ≤ S ∧ 0 ≤ C ∧ ∀ U, R ≤ U → ∀ (B : G ≃ G),
      LipschitzWith K B → ∃ z : G,
        Centred μ e (moved B z 1) r S (C * energy H μ B U) := by
  obtain ⟨T,M,hT,hM,c⟩ := compare_relative H μ K (r+1)
  obtain ⟨S,C,hS,hC,h⟩ := centre_of_comparison H μ K r
  refine ⟨1+T,S,C*M,by linarith,hS,mul_nonneg hC hM,fun U hU B hf => ?_⟩
  rw [mul_assoc]
  exact h B hf _ (c B hf 1 zero_lt_one 1 U (by rwa [one_mul]))

end QINilpotent.PaperII.Energy
