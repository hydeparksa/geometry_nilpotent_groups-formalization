module

public import QINilpotent.PaperI.ThresholdContact.Marked
public import QINilpotent.PaperI.ExampleMetric.Bi
public import QINilpotent.PaperI.ListSquare.Basic
public import QINilpotent.PaperI.Residual.Actual

/-! The uniform first-layer estimate supplies the same intrinsic exponent on every subgroup, for all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ H e} {S : Action H (Hilbert μ)}
    {θ : V →ₗ[ℝ] Values V (Hilbert μ)} (h : F.Marked e S θ)
open Examples

variable {K a : ℝ} (hK : 0 < K)
    (bound : ∀ r : ℝ, 1 ≤ r → ∀ g, Paths.length e g ≤ r →
      ∀ᵐ ω ∂μ, ‖error O e F θ g ω‖ ≤ K*r^a)

def Strict (F : Cocycle μ H e) (θ : V →ₗ[ℝ] Values V (Hilbert μ)) :=
  ∃ K : ℝ, 0 < K ∧ ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ r : ℝ, 1 ≤ r →
    ∀ g, Paths.length e g ≤ r → ∀ᵐ ω ∂μ, ‖error O e F θ g ω‖ ≤ K*r^a

theorem lengths (J : Subgroup H) (B : Set J) (compact : IsCompact B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ, ∀ g ∈ B^n, Paths.length e g.val ≤ R * n := by
  obtain ⟨r,h⟩ := compact.exists_bound_of_continuousOn
    (e.exp.symm.continuous.comp continuous_subtypeVal).continuousOn
  refine ⟨max 1 r,le_max_left _ _,ball_bound (a := fun g : J => Paths.length e g.val)
    (Paths.length_one _) (fun x y => Paths.length_mul e _ _) (fun g hg => ?_)⟩
  exact (Paths.length_log _ _).trans ((h g hg).trans (le_max_right _ _))

include h hK bound

theorem bounded_power (J : Subgroup H) (l : Dual ℝ Plane) :
    PowerOn J (fun g p => size p (Scalar.integral e S
      (((initial e S e θ).original O).flip l) g)) a := by
  intro B hc
  obtain ⟨R,hR,hr⟩ := lengths J B hc
  have hp := zero_lt_one.trans_le hR
  let k := ‖l.toContinuousLinearMap‖ * K * R^a
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨_,Allowance.const k hk,fun n hn g hg p ph pt => ?_⟩
  let A := k * (n : ℝ)^a
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hA : 0 ≤ A := by unfold A; positivity
  have hB := bound (R*n) (one_le_mul_of_one_le_of_one_le hR hn') g.val (hr _ _ hg)
  let x := Scalar.integral e S (((initial e S e θ).original O).flip l) g.val
  have le : ∀ᵐ ω ∂μ, |x ω| ≤ |A| := by
    filter_upwards [hB,error_eq C O h l g.val] with ω ho eq
    change l _ = x ω at eq
    rw [← eq,abs_of_nonneg hA,← Real.norm_eq_abs]
    refine (l.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left ho (norm_nonneg _)).trans ?_)
    rw [Real.mul_rpow hp.le (by positivity)]
    unfold A k
    exact le_of_eq (by ring)
  have he := lp_le_ae (Lp.memLp x).aestronglyMeasurable
    (HasMoments.const A p pt) le
  rw [lp_const (le_trans (by norm_num) ph : 1 ≤ p),Real.norm_of_nonneg hA] at he
  exact he

end Contact

end Threshold

end QINilpotent.PaperI
