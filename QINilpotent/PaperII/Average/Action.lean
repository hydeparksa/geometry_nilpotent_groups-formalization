module

public import QINilpotent.PaperII.Kernel.Moments
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Averaging the right translations of a function takes place in
a real Hilbert space. We first keep only the properties of the
translations used in the estimate. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

structure OrthogonalAction (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : G →* (E →L[ℝ] E)
  norm : ∀ g u, ‖act g u‖ = ‖u‖
  cont : ∀ u, Continuous fun g => act g u

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthogonalAction G E)

theorem one (u : E) : ρ.act 1 u = u := by rw [map_one]; rfl

theorem mul (g h : G) (u : E) : ρ.act (g*h) u = ρ.act g (ρ.act h u) := by
  rw [map_mul]
  rfl

theorem inner_inv (g : G) (u z : E) : ⟪z,ρ.act g u⟫ = ⟪ρ.act g⁻¹ z,u⟫ := by
  have eq (a : E) : ⟪ρ.act g a,ρ.act g u⟫ = ⟪a,u⟫ := by
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add,ρ.norm]
  simpa only [← ρ.mul,mul_inv_cancel,ρ.one] using eq (ρ.act g⁻¹ z)

noncomputable def scale (D : Dilations G) {r : ℝ} (hr : 0 < r) : OrthogonalAction G E where
  act := ρ.act.comp (D.δ r).toMonoidHom
  norm _ _ := ρ.norm _ _
  cont u := (ρ.cont u).comp (D.continuous hr)

theorem scale_act (D : Dilations G) {r : ℝ} (hr : 0 < r) (g : G) :
    (ρ.scale D hr).act g = ρ.act (D.δ r g) := rfl

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

theorem integrable (φ : Kernel e) (u : E) :
    Integrable (fun y => φ.val y • ρ.act y u) μ :=
  ((test_cont φ).smul (ρ.cont u)).integrable_of_hasCompactSupport (test_compact φ).smul_right

noncomputable def cost (μ : Measure G) (φ : Kernel e) := ∫ y, ‖φ.val y‖ ∂μ

omit [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
theorem cost_nonneg (φ : Kernel e) : 0 ≤ cost μ φ := integral_nonneg fun _ => norm_nonneg _

omit [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
theorem young (φ : Kernel e) (u : E) :
    ‖∫ y, φ.val y • ρ.act y u ∂μ‖ ≤ cost μ φ * ‖u‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul,ρ.norm,cost,integral_mul_const]

noncomputable def average : Kernel e →ₗ[ℝ] E →L[ℝ] E where
  toFun φ := LinearMap.mkContinuous
    { toFun := fun u => ∫ y, φ.val y • ρ.act y u ∂μ
      map_add' := fun u v => by
        simp only [map_add,smul_add,integral_add (ρ.integrable μ φ u) (ρ.integrable μ φ v)]
      map_smul' := fun t u => by
        simp only [map_smul,smul_comm _ t,integral_smul,RingHom.id_apply] }
    (cost μ φ) (ρ.young μ φ)
  map_add' φ ψ := by
    ext u
    exact (integral_congr_ae (ae_of_all _ fun y => add_smul (φ.val y) (ψ.val y) (ρ.act y u))).trans
      (integral_add (ρ.integrable μ φ u) (ρ.integrable μ ψ u))
  map_smul' t φ := by
    ext u
    exact (integral_congr_ae (ae_of_all _ fun y => mul_smul t (φ.val y) (ρ.act y u))).trans
      (integral_smul t _)

theorem avg (φ : Kernel e) (u : E) :
    ρ.average μ φ u = ∫ y, φ.val y • ρ.act y u ∂μ := rfl

theorem norm_average (φ : Kernel e) : ‖ρ.average μ φ‖ ≤ cost μ φ :=
  ContinuousLinearMap.opNorm_le_bound _ (cost_nonneg μ φ) (ρ.young μ φ)

theorem inner_avg [CompleteSpace E] (φ : Kernel e) (u z : E) :
    ⟪z,ρ.average μ φ u⟫ = ∫ y, φ.val y * ⟪z,ρ.act y u⟫ ∂μ := by
  have eq := (innerSL ℝ z).integral_comp_comm (ρ.integrable μ φ u)
  simpa only [innerSL_apply_apply,real_inner_smul_right] using! eq.symm

end OrthogonalAction
end QINilpotent.PaperII
