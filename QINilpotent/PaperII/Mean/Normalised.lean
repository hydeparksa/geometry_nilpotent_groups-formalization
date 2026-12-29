module

public import QINilpotent.PaperII.Mean.Differential

/-! The exact change of scale for the spatial differential and
logarithmic velocity. Both are proved by differentiating the same
two-point identity with the base point held fixed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier
open Profile

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

noncomputable def normalSpace (F : G → G) (r : ℝ) (x : G) :=
  jacobian e (φ.mean H (PaperII.rescale D F x r) 1) 1

noncomputable def normalTime (F : G → G) (r : ℝ) (x : G) :=
  φ.time H (PaperII.rescale D F x r) 1 1

theorem log_change (hf : Continuous F) (hr : 0 < r) (hs : 0 < s) (x y : G) :
    let U := PaperII.rescale D F x r
    D.linear e r (e.exp.symm ((φ.mean H U 1 1)⁻¹ * φ.mean H U s y)) =
      e.exp.symm ((φ.mean H F r x)⁻¹ * φ.mean H F (r*s) (x * D.δ r y)) := by
  apply e.exp.injective
  simp only [D.linear_exp e hr,e.exp.apply_symm_apply,φ.mean_rescale H hf _ _ hr hs,
    φ.mean_rescale H hf _ _ hr zero_lt_one,map_one,mul_one,map_mul,map_inv,
    MulEquiv.apply_symm_apply,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem normal_space (hf : Continuous F) (hr : 0 < r) (x : G) (v : L) :
    D.linear e r (φ.normalSpace H F r x v) =
      jacobian e (φ.mean H F r) x (D.linear e r v) := by
  let U := PaperII.rescale D F x r
  let A := D.linear e r
  have sm := φ.smooth_at_scale H (continuous_rescale D hf x hr) zero_lt_one
  have d := A.hasFDerivAt.comp 0 (sm.hasJacobian H.smooth 1)
  have f := (φ.smooth_at_scale H hf hr).hasJacobian H.smooth x
  have h : HasFDerivAt (fun z => e.exp.symm ((φ.mean H F r x)⁻¹ *
      φ.mean H F r (x * e.exp z))) (jacobian e (φ.mean H F r) x) (A 0) := by
    rw [map_zero]
    exact f
  have q := h.comp 0 A.hasFDerivAt
  have eq (z : L) :
      A (e.exp.symm ((φ.mean H U 1 1)⁻¹ * φ.mean H U 1 (1 * e.exp z))) =
      e.exp.symm ((φ.mean H F r x)⁻¹ * φ.mean H F r (x * e.exp (A z))) := by
    simpa only [one_mul,mul_one,A,D.linear_exp e hr] using!
      φ.log_change H hf hr zero_lt_one x (e.exp z)
  have eq' := d.unique (q.congr_of_eventuallyEq (Eventually.of_forall eq))
  exact DFunLike.congr_fun eq' v

theorem normal_time (hf : Continuous F) (hr : 0 < r) (x : G) :
    D.linear e r (φ.normalTime H F r x) = φ.time H F r x := by
  have a := (D.linear e r).hasFDerivAt.comp_hasDerivAt 0
    (φ.time_deriv H (continuous_rescale D hf x hr) zero_lt_one 1)
  apply a.unique
  refine (φ.time_deriv H hf hr x).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simpa only [Function.comp_apply,one_mul,map_one,mul_one] using!
    φ.log_change H hf hr (Real.exp_pos s) x 1

theorem origin_hom (A : G →* G) (ha : Continuous A) :
    jacobian e (φ.mean H A 1) 1 = e.logHom e A ha ∧ φ.time H A 1 1 = 0 := by
  constructor
  · rw [show φ.mean H A 1 = A from funext (φ.mean_hom H A ha zero_lt_one),jacobian_hom e A ha]
  · have d := φ.time_deriv H ha zero_lt_one 1
    simp only [φ.mean_hom H A ha zero_lt_one,φ.mean_hom H A ha (mul_pos zero_lt_one
      (Real.exp_pos _))] at d
    exact d.unique (hasDerivAt_const _ _)

end Mollifier
end QINilpotent.PaperII
