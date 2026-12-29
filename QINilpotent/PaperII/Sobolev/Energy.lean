module

public import QINilpotent.PaperII.Sobolev.Projection

/-! Compare the maximum of the component norms with the Hilbert
norm of the whole gradient, and identify the projected entries
almost everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Sobolev
open OrthogonalAction
open Projected
open scoped InnerProductSpace

variable {α G : Type*} [Fintype α] [MeasurableSpace G] {μ : Measure G}

noncomputable def energy (f : α → Square μ) := Real.sqrt (∑ p, ‖f p‖^2)

theorem norm_le_energy (f : α → Square μ) : ‖f‖ ≤ energy f := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro p
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
    (Finset.single_le_sum (s := Finset.univ) (f := fun q => ‖f q‖^2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p))

theorem energy_le (f : α → Square μ) : energy f ≤ Real.sqrt (Fintype.card α) * ‖f‖ := by
  have eq : ∑ _p : α, ‖f‖^2 = (Fintype.card α : ℝ) * ‖f‖^2 := by simp
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f p) 2))).trans_eq ?_
  rw [eq,Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)]

noncomputable def normTwo (μ : Measure G) (X : G → EuclideanSpace ℝ α) :=
  Real.sqrt (∫ g, ‖X g‖^2 ∂μ)

theorem energy_eq {f : α → Square μ} {X : G → EuclideanSpace ℝ α}
    (h : ∀ p, (f p : G → ℝ) =ᵐ[μ] fun g => X g p) : energy f = normTwo μ X := by
  have eq (p : α) : ‖f p‖^2 = ∫ g, ‖f p g‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have int (p : α) : Integrable (fun g => ‖f p g‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (f p) (f p)
  unfold energy normTwo
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun p _ => int p)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with g hg
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ => by rw [hg p]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Submodule ℝ (EuclideanSpace ℝ (κ × ι)))

theorem projected_ae {f : κ × ι → Square μ} {X : G → EuclideanSpace ℝ (κ × ι)}
    (h : ∀ p, (f p : G → ℝ) =ᵐ[μ] fun g => X g p) (p : κ × ι) :
    (Projected.apply (M := Square μ) (projection B) f p : G → ℝ) =ᵐ[μ]
      fun g => (Bᗮ.starProjection (X g)) p := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have sm (q : κ × ι) := Lp.coeFn_smul (projection B p q) (f q)
  filter_upwards [ae_all_iff.mpr h,ae_all_iff.mpr sm] with g hg sg
  rw [Finset.sum_apply,← projection_apply]
  exact Finset.sum_congr rfl fun q _ => by rw [sg q,Pi.smul_apply,hg q]

end Sobolev
end QINilpotent.PaperII
