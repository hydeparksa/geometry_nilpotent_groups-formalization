module

public import QINilpotent.PaperI.SmoothOrbit.Growth

/-! Uniform control of the average and all its required derivatives on a finite set of directions. -/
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

namespace Frame.Kernel

omit [FiniteDimensional ℝ L] in
theorem costs {X : Set L} (hX : X.Finite) :
    ∃ J : ℝ, weight K.φ ≤ J ∧ ∀ x ∈ X, weight (K.div x) ≤ J := by
  obtain ⟨J,hJ⟩ :=
    ((hX.image (fun x => weight (K.div x))).insert (weight K.φ)).bddAbove
  exact ⟨J,hJ (mem_insert _ _),fun x hx =>
    hJ (mem_insert_of_mem _ (mem_image_of_mem _ hx))⟩

variable {j : ℕ} {A B J : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (bounds : ∀ z ∈ tsupport K.φ,
      ‖embed (samples R α F (8^j) z)‖ ≤ (2 : ℝ)^j * A ∧
      ‖samples R α F (8^j) z‖ ≤ (2 : ℝ)^j * B)

include ha hb bounds

theorem weighted {b : Params n → ℝ} (bc : Continuous b) (bk : HasCompactSupport b)
    (bs : Function.support b ⊆ tsupport K.φ) (bj : weight b ≤ J) :
    ‖embed (weigh b (samples R α F (8^j)))‖ ≤ 2^j * (J * A) ∧
    ‖weigh b (samples R α F (8^j))‖ ≤ 2^j * (J * B) := by
  rw [weigh_embed bc bk (samples_cont _)]
  constructor
  · apply (weigh_bound bc bk (fun z hz => (bounds z (bs hz)).1)).trans
    rw [mul_left_comm _ J]
    exact mul_le_mul_of_nonneg_right bj (by positivity)
  · apply (weigh_bound bc bk (fun z hz => (bounds z (bs hz)).2)).trans
    rw [mul_left_comm _ J]
    exact mul_le_mul_of_nonneg_right bj (by positivity)

theorem sizes (hJ : weight K.φ ≤ J) :
    ‖embed (K.smoothValue R α (8^j))‖ ≤ 2^j * (J * A) ∧
    ‖K.smoothValue R α (8^j)‖ ≤ 2^j * (J * B) := by
  rw [smoothValue,map_neg,norm_neg,norm_neg]
  exact K.weighted ha hb bounds K.smooth.continuous K.compact (subset_tsupport _) hJ

omit [FiniteDimensional ℝ L] ha hb bounds in
theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
    {M : ℝ} (h : ‖y‖ ≤ 2^j * M) : ‖-((8^j : ℝ)⁻¹ • y)‖ ≤ M / (2^j)^2 := by
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2^j * M * (2^j)^2 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [show (8:ℝ) = 2^3 by norm_num,pow_right_comm 2 3 j]; ring

include C in
theorem residual (x : L) (hx : weight (K.div x) ≤ J) :
    ‖embed (α x - K.candidate R α (8^j) x)‖ ≤ (J * A) / (2^j)^2 ∧
    ‖α x - K.candidate R α (8^j) x‖ ≤ (J * B) / (2^j)^2 := by
  obtain ⟨h₁,h₂⟩ := K.weighted ha hb bounds (K.div_cont C x) (K.compact_div x)
    (K.support_div x) hx
  rw [candidate,sub_add_cancel_left,map_neg,map_smul]
  exact ⟨rescale h₁,rescale h₂⟩

end Frame.Kernel

end QINilpotent.PaperI.Window
