module

public import QINilpotent.PaperII.Average.Adjoint

/-! The derivative of an averaged vector is obtained by differentiating
the kernel on the right. Inversion reduces the computation to the
moving-test formula for left invariant fields. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
    (law : smoothLaw e)

omit [SecondCountableTopology G] in
theorem moving_avg (φ : Kernel e) (u : E) (v : L) (t : ℝ) :
    ρ.act (e.exp (t • v)) (ρ.average μ φ u) =
      ∫ y, (Weak.shift law (-v) t (reflect φ)).val y • ρ.act y⁻¹ u ∂μ := by
  let a := e.exp (t • v)
  have eq (y : G) : (Weak.shift law (-v) t (reflect φ)).val (a*y)⁻¹ = φ.val y := by
    rw [Weak.shift_val,neg_smul,smul_neg,neg_neg,reflect_val]
    change φ.val (((a * y)⁻¹ * a)⁻¹) = _
    simp [mul_assoc]
  rw [avg,← (ρ.act a).integral_comp_comm (ρ.integrable μ φ u),
    ← integral_inv_eq_self (fun y => (Weak.shift law (-v) t (reflect φ)).val y • ρ.act y⁻¹ u) μ,
    ← integral_mul_left_eq_self (fun y => (Weak.shift law (-v) t (reflect φ)).val y⁻¹ •
      ρ.act y⁻¹⁻¹ u) a]
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [eq,inv_inv,ρ.mul,map_smul])

theorem deriv_avg (φ : Kernel e) (u : E) (v : L) (t : ℝ) :
    HasDerivAt (fun s => ρ.act (e.exp (s • v)) (ρ.average μ φ u))
      (ρ.act (e.exp (t • v)) (ρ.average μ (diff law v φ) u)) t := by
  let f : C(G,E) := ⟨fun y => ρ.act y⁻¹ u,(ρ.cont u).comp continuous_inv⟩
  have der := moving_vector μ law f (-v) (reflect φ) t
  simp_rw [ρ.moving_avg μ law]
  simpa only [Weak.shift_val,map_neg,LinearMap.neg_apply,Submodule.coe_neg,Pi.neg_apply,neg_neg,
    diff,LinearMap.comp_apply,reflect_twice] using! der

omit [SecondCountableTopology G] in
theorem integral_diff [IsMulRightInvariant μ] (φ : Kernel e) (v : L) :
    (∫ y, (diff law v φ).val y ∂μ) = 0 := by
  have k := regular_derivative μ law v (f := (1 : C(G,ℝ))) (g := 0)
    (fun _ t => hasDerivAt_const t (1 : ℝ))
  have ev := DFunLike.congr_fun k (reflect φ)
  rw [weakField_apply,regular_apply,regular_apply] at ev
  rw [diff,LinearMap.comp_apply,integral_reflect]
  simpa using ev

end OrthogonalAction
end QINilpotent.PaperII
