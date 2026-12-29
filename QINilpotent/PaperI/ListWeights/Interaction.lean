module

public import QINilpotent.PaperI.ListWeights.Positive

/-! Cancellation against a slower kernel gains the ratio of the scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)

namespace Control

noncomputable def mass (_H : Control σ e ν R N) := ν.real (disc e R) * N

noncomputable def interaction (H : Control σ e ν R N) := H.mass * H.W

omit [FiniteDimensional ℝ L] [BorelSpace L] [BorelSpace G] [IsHaarMeasure ν] in
theorem mass_nonneg : 0 ≤ H.mass := mul_nonneg measureReal_nonneg H.regular.nonneg

omit [FiniteDimensional ℝ L] [BorelSpace L] [BorelSpace G] [IsHaarMeasure ν] in
theorem interaction_nonneg : 0 ≤ H.interaction := mul_nonneg H.mass_nonneg H.dom.variation

include P H

theorem error [T2Space G] (hf : Regular e R N f) (hk : Regular e R N k)
    {i j : ℤ} (ij : i ≤ j) (x : Hilbert μ) :
    ‖σ.kernel ν hS k i (σ.kernel ν hS f j x) - (∫ g, k g ∂ν) • σ.kernel ν hS f j x‖ ≤
      H.interaction * decay H.ρ i j * ‖x‖ := by
  let y := σ.kernel ν hS f j x
  let c := H.W * decay H.ρ i j * ‖x‖
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg H.dom.variation
    (decay_nonneg H.shrinks.ratio i j)) (norm_nonneg _)
  have he (g : G) : ‖k g • S.T (σ.act i g) y - k g • y‖ ≤ |k g| * c := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    by_cases hg : g ∈ disc e R
    · exact mul_le_mul_of_nonneg_left (H.variation hS P hf ij hg x) (abs_nonneg _)
    simp only [hk.outside g hg,abs_zero,zero_mul,le_refl]
  rw [σ.kernel_apply,← integral_smul_const,
    ← integral_sub (σ.kernel_int ν hS k i y) ((weight_int ν k).smul_const y)]
  apply (norm_integral_le_of_norm_le ((weight_int ν k).abs.mul_const c)
    (ae_of_all ν he)).trans
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (hk.mass ν) hc).trans_eq (by
    simp only [interaction,mass,c,mul_assoc])

theorem both [T2Space G] [IsInvInvariant ν] (hf : Regular e R N f)
    (hk : Regular e R N k) (hm : ∫ g, k g ∂ν = 0)
    {i j : ℤ} (ij : i ≤ j) (x y : Hilbert μ) :
    |⟪σ.kernel ν hS k i x,σ.kernel ν hS f j y⟫| ≤
      H.interaction * decay H.ρ i j * ‖x‖ * ‖y‖ := by
  rw [σ.kernel_adjoint]
  have b := H.error hS P hf hk.reverse ij y
  rw [mass_reflect,hm,zero_smul,sub_zero] at b
  rw [mul_right_comm _ ‖x‖,mul_comm _ ‖x‖]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

theorem almost [T2Space G] [IsInvInvariant ν] (hf : Regular e R N f)
    (hm : ∫ g, f g ∂ν = 0) : Almost (σ.kernel ν hS f) H.interaction H.ρ :=
  fun ij => H.both hS P hf hf hm ij

theorem approx [T2Space G] [IsInvInvariant ν] (hf : Regular e R N f)
    (hm : ∫ g, f g ∂ν = 0) :
    Approx (σ.kernel ν hS f) (σ.kernel ν hS H.k) H.interaction H.ρ := by
  intro i j x
  split_ifs with ij
  · have b := H.error hS P hf H.regular ij x
    rw [H.bubble.unit,one_smul,norm_sub_rev] at b
    exact b
  rw [zero_sub,norm_neg]
  let z := σ.kernel ν hS H.k i (σ.kernel ν hS f j x)
  rcases (norm_nonneg z).eq_or_lt with he|hl
  · rw [← he]
    exact mul_nonneg (mul_nonneg H.interaction_nonneg (decay_nonneg H.shrinks.ratio _ _))
      (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hl
  change ‖z‖ * ‖z‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq,decay_symm]
  have b := H.both hS P H.regular hf hm (le_of_not_ge ij) x z
  rw [show ⟪z,z⟫ = ⟪σ.kernel ν hS f j x,σ.kernel ν hS H.k i z⟫ by
    conv_lhs => lhs; change σ.kernel ν hS H.k i (σ.kernel ν hS f j x)
    rw [σ.kernel_adjoint,H.bubble.symmetric]]
  exact (le_abs_self _).trans b

end Control

end QINilpotent.PaperI.Transfer
