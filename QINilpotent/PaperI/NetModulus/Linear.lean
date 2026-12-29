module

public import QINilpotent.PaperI.NetModulus.Composition

/-! Locally Lipschitz maps with polynomially bounded Lipschitz constants. In particular every linear map between the coordinate spaces is controlled. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]
    {f : Ω → E → F} {g : Ω → E → U} {h : Ω → F → U}

theorem power_cancel {R : ℝ} (hR : 0 < R) (k d : ℕ) :
    R^d * (R^(k+d))⁻¹ = (R^k)⁻¹ := by
  rw [pow_add,mul_inv,← mul_assoc,mul_comm (R^d),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem Controlled.of_lip (zero : ∀ ω, f ω 0 = 0) {d : ℕ}
    (lip : ∀ᶠ R : ℝ in atTop, ∀ ω x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      dist (f ω x) (f ω y) ≤ R^d * dist x y) : Controlled f := by
  refine ⟨⟨d+1,by omega,?_⟩,fun k => ⟨k+d,?_⟩⟩
  · filter_upwards [lip,eventually_ge_atTop (0:ℝ)] with R h hR ω x hx
    have hh := h ω x 0 hx (by rwa [norm_zero])
    rw [zero,dist_zero_right,dist_zero_right] at hh
    rw [pow_succ]
    exact hh.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  · filter_upwards [lip,eventually_gt_atTop (0:ℝ)] with R h hR ω x y hx hy hd
    exact (h ω x y hx hy).trans ((mul_le_mul_of_nonneg_left hd
      (by positivity)).trans_eq (power_cancel hR _ _))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem controlled_linear (A : E →ₗ[ℝ] F) :
    Controlled (fun _ : Ω => fun x => A x) := by
  let T := A.toContinuousLinearMap
  apply Controlled.of_lip (d := 1) (fun _ => map_zero A)
  filter_upwards [eventually_ge_atTop ‖T‖] with R hR ω x y _ _
  rw [pow_one,dist_eq_norm,dist_eq_norm,← map_sub]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

end QINilpotent.PaperI.Geometry
