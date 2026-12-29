module

public import QINilpotent.PaperI.HessianMoment.Arithmetic

/-! Only one derivative of the logarithmic comparison is needed to differentiate the principal part. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω M : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {a b x y : Ω → M} {f g : ℝ → Ω → M}

theorem rate_div {a x : Ω → ℝ} {f : ℝ → Ω → ℝ} (u : Rate μ f a x) (r : ℝ) :
    Rate μ (fun t ω => f t ω / r) (fun ω => a ω / r) (fun ω => x ω / r) := by
  simpa only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,div_eq_inv_mul] using!
    u.linear (r⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

theorem rate_principal {U : Type*} [AddCommGroup U] [Module ℝ U]
    (T : Triple U ℝ) (P : M →ₗ[ℝ] U) (i : U)
    (u : Rate μ f a x) {k : ℝ → Ω → ℝ} {b y : Ω → ℝ} (v : Rate μ k b y) :
    Rate μ (fun t ω => -k t ω + T.T (P (f t ω)) (P (f t ω)) i / 2)
      (fun ω => -b ω + T.T (P (a ω)) (P (a ω)) i / 2)
      (fun ω => -y ω + (T.T (P (x ω)) (P (a ω)) i + T.T (P (a ω)) (P (x ω)) i) / 2) := by
  let B : M →ₗ[ℝ] Dual ℝ M := LinearMap.mk₂ ℝ
    (fun z w => T.T (P z) (P w) i)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have he : Rate μ (fun t ω => -k t ω) (fun ω => -b ω) (fun ω => -y ω) :=
    v.linear (-LinearMap.id)
  exact rate_add he (rate_div (rate_bilinear u u B) 2)

end QINilpotent.PaperI.Powers
