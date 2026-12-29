module

public import QINilpotent.PaperII.Primitive.Smooth

/-! Local bounds on the smoothed forms and their primitives.
The loss in radius is at most one, independently of the smoothing scale. -/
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

theorem average_bound {M : ℝ} (h : ∀ t ∈ ball 0 φ.rOut, ‖A (x-t)‖ ≤ M) :
    ‖Leaf.avg volume φ A x‖ ≤ M := by
  let η := φ.normed (volume : Measure ℂ)
  have a : Integrable (fun y => η y * M) := φ.integrable_normed.mul_const _
  change ‖∫ y, η y • A (x-y)‖ ≤ M
  refine (norm_integral_le_of_norm_le a ?_).trans ?_
  · filter_upwards with y
    by_cases b : η y = 0
    · rw [norm_smul,b,norm_zero,zero_mul,zero_mul]
    have n : 0 ≤ η y := φ.nonneg_normed y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg n]
    apply mul_le_mul_of_nonneg_left _ n
    apply h
    rwa [← φ.support_normed_eq (μ := volume)]
  rw [integral_mul_const,show ∫ y, η y = 1 from φ.integral_normed,one_mul]

theorem within {w : ℂ} (e : x ∈ closedBall w r) (m : y ∈ ball 0 φ.rOut)
    (b : φ.rOut ≤ t) : x - y ∈ closedBall w (r+t) := by
  rw [mem_closedBall,dist_eq_norm,sub_right_comm]
  apply (norm_sub_le _ _).trans
  exact add_le_add (by simpa [mem_closedBall, dist_eq_norm] using e)
    ((by simpa [mem_ball] using m : ‖y‖ < φ.rOut).le.trans b)

theorem bounded (l : LocallyLipschitz p) (b : LocallyLipschitz q) (c : IsCompact s) :
    ∃ C : ℝ≥0, ∀ x ∈ s, ‖form p q x‖ ≤ C := by
  obtain ⟨g,k,v,u⟩ := extend b c
  obtain ⟨R,a⟩ := c.exists_bound_of_continuousOn l.continuous.continuousOn
  refine ⟨R.toNNReal*k,fun x m => ?_⟩
  rw [form,(u x m).fderiv_eq,norm_smul,NNReal.coe_mul]
  exact mul_le_mul ((a x m).trans (Real.le_coe_toNNReal R)) (norm_fderiv_le_of_lipschitz ℝ v)
    (norm_nonneg _) (by positivity)

theorem uniform (l : LocallyLipschitz p) (b : LocallyLipschitz q)
    {f : ℕ → ℂ → ℂ} (h : ∀ n x, HasFDerivAt (f n) (Leaf.smoothen volume (form p q) n x) x)
    (R : ℝ) : ∃ C : ℝ≥0, ∀ n, LipschitzOnWith C (f n) (closedBall 0 R) := by
  obtain ⟨C,c⟩ := bounded l b (isCompact_closedBall 0 (R+1))
  refine ⟨C,fun n => (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ => (h n x).hasFDerivWithinAt) (fun x m => ?_)⟩
  apply NNReal.coe_le_coe.mp
  apply average_bound
  intro t d
  apply c _ (within m d _)
  change 1/(n+1 : ℝ) ≤ 1
  exact div_le_self (by norm_num) (by simp)

end QINilpotent.PaperII.Primitive
