module

public import QINilpotent.PaperII.Phase.Fixed
public import Mathlib.Analysis.Complex.Liouville

/-! For an entire Lipschitz function each fixed increment
is bounded, hence constant. Apply this argument to smooth averages
and pass directly to the pointwise limit. -/
@[expose] public section
namespace QINilpotent.PaperII.EntirePlane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open Phase

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} {u : ℂ → V} {s : Set ℂ} {x y : ℂ} {ι : Type*}
variable {f : ℂ → ℂ} {k : ℝ≥0} {φ : ContDiffBump (0 : ℂ)}

theorem average (l : LipschitzWith k f) (h : ∀ᵐ x, fderiv ℝ f x I = I * fderiv ℝ f x 1)
    (φ : ContDiffBump (0 : ℂ)) : Differentiable ℂ (Leaf.avg volume φ f) := by
  intro x
  refine differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨(Leaf.avg_smooth l.continuous).differentiable (by simp) x,?_⟩
  rw [Leaf.avg_diff l]
  let A (t : ℂ) := φ.normed volume t • fderiv ℝ f (x-t)
  have m : Integrable A := Primitive.convolution_int (Leaf.local_diff l) φ x
  change (∫ t, A t) I = I • (∫ t, A t) 1
  rw [ContinuousLinearMap.integral_apply m,ContinuousLinearMap.integral_apply m,← integral_smul]
  apply integral_congr_ae
  filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h]
    with t d
  change fderiv ℝ f (x-t) I = I * fderiv ℝ f (x-t) 1 at d
  simp only [A,smul_apply,real_smul,smul_eq_mul,d]
  ring

theorem increment (l : LipschitzWith k f) (d : Differentiable ℂ f) (x y : ℂ) :
    f (x+y) - f x = f y - f 0 := by
  let g (z) := f (z+y) - f z
  have t : Differentiable ℂ g := (d.comp (differentiable_id.add_const y)).sub d
  have w : Bornology.IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨k * ‖y‖,?_⟩
    rintro _ ⟨z,rfl⟩
    simpa [g,dist_eq_norm] using l.dist_le_mul (z+y) z
  simpa only [g,zero_add] using t.apply_eq_apply_of_bounded w x 0

theorem liouville (l : LipschitzWith k f) (h : ∀ᵐ x, fderiv ℝ f x I = I * fderiv ℝ f x 1)
    (x y : ℂ) : f (x+y) - f x = f y - f 0 := by
  let g := Leaf.smoothen volume f
  have t (n : ℕ) : LipschitzWith k (g n) := by
    have d : Differentiable ℝ (g n) :=
      (Leaf.avg_smooth l.continuous).differentiable (by simp)
    exact lipschitzWith_of_nnNorm_fderiv_le d fun z =>
      NNReal.coe_le_coe.mp (Leaf.smoothen_bound l n z)
  have v (z) : Tendsto (fun n => g n z) atTop (𝓝 (f z)) := Leaf.smoothen_limit l.continuous z
  apply tendsto_nhds_unique ((v (x+y)).sub (v x))
  exact ((v y).sub (v 0)).congr' (.of_forall fun n => (increment (t n) (average l h _) x y).symm)

end QINilpotent.PaperII.EntirePlane
