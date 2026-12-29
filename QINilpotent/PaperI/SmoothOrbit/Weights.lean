module

public import QINilpotent.PaperI.SmoothOrbit.Samples

/-! Integrating a compactly supported weight against fourth-moment samples. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

noncomputable def weigh (b : Params n → ℝ) (w : Params n → Fourth μ) :=
  ∫ z, b z • w z

noncomputable def weight (b : Params n → ℝ) := ∫ z, ‖b z‖

variable {b : Params n → ℝ} {w : Params n → Fourth μ} (hb : Continuous b)
    (kb : HasCompactSupport b) (hw : Continuous w)
include hb kb

theorem weigh_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Params n → E}
    {M : ℝ} (h : ∀ z ∈ Function.support b, ‖p z‖ ≤ M) :
    ‖∫ z, b z • p z‖ ≤ weight b * M := by
  rw [weight,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hb.integrable_of_hasCompactSupport kb).norm.mul_const M)
  filter_upwards with z
  rcases eq_or_ne (b z) 0 with hz | hz
  · simp [hz]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)

include hw

theorem weigh_embed : embed (weigh b w) = ∫ z, b z • embed (w z) := by
  have int : Integrable (fun z => b z • w z) volume :=
    (hb.smul hw).integrable_of_hasCompactSupport kb.smul_right
  rw [weigh,← embed.integral_comp_comm int]
  simp only [map_smul]

theorem weigh_test (y : Hilbert μ) :
    ⟪embed (weigh b w),y⟫ = ∫ z, b z * ⟪embed (w z),y⟫ := by
  have int : Integrable (fun z => b z • embed (w z)) volume :=
    (hb.smul (embed.continuous.comp hw)).integrable_of_hasCompactSupport kb.smul_right
  rw [weigh_embed hb kb hw,real_inner_comm]
  change innerSL ℝ y (∫ z, b z • embed (w z)) = _
  rw [← (innerSL ℝ y).integral_comp_comm int]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change ⟪y,b z • embed (w z)⟫ = _
    rw [real_inner_smul_right,real_inner_comm])

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem weigh_centred (h : ∀ z, embed (w z) ∈ (Space.fixed S ⊤).Wᗮ) :
    embed (weigh b w) ∈ (Space.fixed S ⊤).Wᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have he (z : Params n) : ⟪embed (w z),y⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp (h z) _ hy
  rw [real_inner_comm,weigh_test hb kb hw]
  simp [he]

end QINilpotent.PaperI.Window
