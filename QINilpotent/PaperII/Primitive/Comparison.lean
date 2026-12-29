module

public import QINilpotent.PaperII.Primitive.Limit

/-! Freeze the coefficient at the centre of a ball. After
subtracting the corresponding multiple of the smoothed function,
the remaining derivative is small throughout the ball. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}
open ContinuousLinearMap
open scoped Convolution

theorem convolution_int (a : LocallyIntegrable A volume) (φ : ContDiffBump (0 : ℂ)) (x : ℂ) :
    Integrable (fun y => φ.normed volume y • A (x-y)) :=
  φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed a x

theorem affine {B : ℂ → Fibre} (a : LocallyIntegrable A volume) (b : LocallyIntegrable B volume)
    (φ : ContDiffBump (0 : ℂ)) (x u : ℂ) :
    Leaf.avg volume φ A x - u • Leaf.avg volume φ B x =
      Leaf.avg volume φ (fun z => A z - u • B z) x := by
  let η := φ.normed (volume : Measure ℂ)
  change (∫ y, η y • A (x-y)) - u • (∫ y, η y • B (x-y)) =
    ∫ y, η y • (A (x-y) - u • B (x-y))
  have t : Integrable (fun y => u • η y • B (x-y)) := (convolution_int b φ x).smul u
  rw [← integral_smul,← integral_sub (convolution_int a φ x) t]
  apply integral_congr_ae
  filter_upwards with y
  erw [smul_sub,smul_comm u]

theorem compare (a : LocallyIntegrable (form p q) volume)
    (h : LipschitzOnWith k p (closedBall x 2)) (w : LipschitzWith l g)
    (e : ∀ z ∈ closedBall x 2, q =ᶠ[𝓝 z] g)
    (d : r ≤ 1) (t : φ.rOut ≤ r) (m : z ∈ closedBall x r) :
    ‖Leaf.avg volume φ (form p q) z - p x • Leaf.avg volume φ (fderiv ℝ g) z‖ ≤
      k * (r+r) * l := by
  rw [affine a (Leaf.local_diff w)]
  apply average_bound
  intro u b
  have v := within m b t
  have v' : z-u ∈ closedBall x 2 := closedBall_subset_closedBall (by linarith : r+r ≤ 2) v
  erw [form,(e _ v').fderiv_eq,← sub_smul,norm_smul]
  refine mul_le_mul ?_ (norm_fderiv_le_of_lipschitz ℝ w) (norm_nonneg _) ?_
  · rw [← dist_eq_norm]
    exact (h.dist_le_mul _ v' _ (by simp)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp v) k.coe_nonneg)
  have : 0 < r := φ.rOut_pos.trans_le t
  positivity

theorem difference (a : LocallyIntegrable (form p q) volume)
    (h : LipschitzOnWith k p (closedBall x 2)) (w : LipschitzWith l g)
    (e : ∀ z ∈ closedBall x 2, q =ᶠ[𝓝 z] g)
    (d : ‖y-x‖ ≤ 1) (t : φ.rOut ≤ ‖y-x‖)
    (b : ∀ z, HasFDerivAt f (Leaf.avg volume φ (form p q) z) z) :
    ‖(f y - p x * Leaf.avg volume φ g y) - (f x - p x * Leaf.avg volume φ g x)‖ ≤
      k * (‖y-x‖ + ‖y-x‖) * l * ‖y-x‖ := by
  let R z := f z - p x * Leaf.avg volume φ g z
  let A z := Leaf.avg volume φ (form p q) z - p x • Leaf.avg volume φ (fderiv ℝ g) z
  have v (z : ℂ) : HasFDerivAt R (A z) z := by
    have j : DifferentiableAt ℝ (Leaf.avg volume φ g) z :=
      (Leaf.avg_smooth w.continuous).differentiable (by simp) _
    unfold A
    rw [← Leaf.avg_diff w]
    exact (b z).sub (j.hasFDerivAt.const_smul (p x))
  exact (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (v z).hasFDerivWithinAt) (fun _ m => compare a h w e d t m)
    (by simp) (by simp [mem_closedBall,dist_eq_norm])

end QINilpotent.PaperII.Primitive
