module

public import QINilpotent.PaperI.BoxReadings.Readings

/-! In the cubic estimate the square root of the aspect ratio is spare. In the action estimate it pays for the moving test direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

variable [IsIsometricSMul G G]
namespace Record
variable (z : Record f M U Q κ σ C n) {α : ℝ}
omit [FiniteDimensional ℝ V] [IsIsometricSMul G G]

noncomputable def cost (α : ℝ) := z.r ^ (3-α) * z.t ^ (1/2:ℝ)

theorem divisor_pos : 0 < z.divisor :=
  mul_pos (inv_pos.mpr z.epos) (inv_pos.mpr (factor_pos z.range.rpos z.tpos))

theorem cost_top (α : ℝ) : z.r ^ (3-α) ≤ z.cost α :=
  le_mul_of_one_le_right (Real.rpow_nonneg z.range.rpos.le _)
    (Real.one_le_rpow z.range.aspect (by norm_num))

theorem cost_middle (α : ℝ) :
    z.r ^ (2-α) * (z.r * z.t ^ (1/2:ℝ)) = z.cost α := by
  rw [← mul_assoc,← Real.rpow_add_one z.range.rpos.ne',show (2:ℝ)-α+1 = 3-α by ring]
  rfl

theorem cost_eq (α : ℝ) : z.divisor * z.cost α = z.ε⁻¹ * z.r ^ (-α) := by
  have hr := z.range.rpos
  have ht := z.tpos
  rw [divisor,cost,Variation.factor,sub_eq_add_neg,Real.rpow_add hr,Real.rpow_ofNat]
  field_simp

variable (s : ∀ n : ℕ, Record f M U Q κ σ C n)

theorem negligible (hα : κ * σ < α) :
    Tendsto (fun n => (s n).divisor * (s n).cost α) atTop (𝓝 0) := by
  have g := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp (radius_large s)
  simp only [Function.comp_def,neg_sub] at g
  simp only [cost_eq]
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (inv_nonneg.mpr (s n).epos.le) (Real.rpow_nonneg (s n).range.rpos.le _)) ?_ g
  filter_upwards [inv_bound s] with n hn
  have b := hn.trans (Real.rpow_le_rpow (s n).tpos.le (s n).range.aspect_le (s n).hs.le)
  rw [← Real.rpow_mul (s n).range.rpos.le] at b
  rw [Real.rpow_sub (s n).range.rpos,Real.rpow_neg (s n).range.rpos.le,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right b (inv_nonneg.mpr (Real.rpow_nonneg (s n).range.rpos.le _))

end Record

end QINilpotent.PaperI.Geometry
