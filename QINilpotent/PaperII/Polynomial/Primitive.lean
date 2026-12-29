module

public import QINilpotent.PaperII.Polynomial.Average

/-! A local divergence formula. Moving one test along the segment
from the origin to a minus y and averaging against a second test
gives primitives for the difference between a convolution and the
first test times the mass of the second. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsFiniteMeasureOnCompacts ν]
    {p k : L → ℝ} {a : L} {r : ℝ}

noncomputable def flux (a : L) (p k : L → ℝ) (l : L →ₗ[ℝ] ℝ) (x : L) :=
  ∫ y in tsupport k, k y * l (a-y) * straightAverage p x (a-y) ∂ν

omit [BorelSpace L] [IsFiniteMeasureOnCompacts ν] in
theorem flux_support (hs : tsupport p ⊆ ball a r) (ht : tsupport k ⊆ ball a r)
    (l : L →ₗ[ℝ] ℝ) : tsupport (flux ν a p k l) ⊆ closedBall a (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  apply hx
  unfold flux
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  suffices straightAverage p x (a-y) = 0 by rw [this,mul_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht'
  by_contra hne
  have b := mem_ball.mp (hs (subset_tsupport _ hne))
  have d := mem_ball.mp (ht hy)
  have bd : dist x (x + t • (a-y)) ≤ r := by
    rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg ht'.1,← dist_eq_norm,dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg ht'.2).trans d.le
  exact hn (mem_closedBall.mpr ((dist_triangle _ _ _).trans (by linarith)))

variable [FiniteDimensional ℝ L]

omit [MeasurableSpace L] [BorelSpace L] in
theorem flux_smooth_pair (hp : ContDiff ℝ ∞ p) (hk : ContDiff ℝ ∞ k)
    (a : L) (l : L →ₗ[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun z : L × L => k z.2 * l (a-z.2) * straightAverage p z.1 (a-z.2)) :=
  ((hk.comp contDiff_snd).mul (l.toContinuousLinearMap.contDiff.comp
    (contDiff_const.sub contDiff_snd))).mul
    ((straight_smooth hp).comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)))

theorem flux_smooth (hp : ContDiff ℝ ∞ p) (hk : ContDiff ℝ ∞ k) (ck : HasCompactSupport k)
    (a : L) (l : L →ₗ[ℝ] ℝ) : ContDiff ℝ ∞ (flux ν a p k l) :=
  smooth_integral ν (flux_smooth_pair hp hk a l) ck

theorem flux_divergence (hp : ContDiff ℝ ∞ p) (hk : ContDiff ℝ ∞ k) (ck : HasCompactSupport k)
    (a x : L) :
    let b := finBasis ℝ L
    ∑ j, fderiv ℝ (flux ν a p k (b.coord j)) x (b j) =
      (∫ y, k y * p (x + a - y) ∂ν) - (∫ y, k y ∂ν) * p x := by
  intro b
  let f := fun j (z y : L) => k y * b.coord j (a-y) * straightAverage p z (a-y)
  have sm (j) : ContDiff ℝ ∞ (Function.uncurry (f j)) := flux_smooth_pair hp hk _ _
  have der (j) := derivative_integral ν (sm j) ck.isCompact x (b j)
  change ∑ j, fderiv ℝ (fun z => ∫ y in tsupport k, f j z y ∂ν) x (b j) = _
  simp_rw [der]
  have int (j) : IntegrableOn (fun y => fderiv ℝ (fun z => f j z y) x (b j)) (tsupport k) ν := by
    have d : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => f j z y) x) :=
      ((sm j).comp (contDiff_snd.prodMk contDiff_fst)).fderiv contDiff_const (by simp)
    exact (d.continuous.clm_apply continuous_const).continuousOn.integrableOn_compact ck
  have left : Integrable (fun y => k y * p (x+a-y)) ν := (hk.continuous.mul (hp.continuous.comp (continuous_const.sub continuous_id :
      Continuous (fun y : L => x+a-y)))).integrable_of_hasCompactSupport ck.mul_right
  rw [← integral_finsetSum _ (fun j _ => int j),← integral_mul_const,← integral_sub left
    ((hk.continuous.integrable_of_hasCompactSupport ck).mul_const _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) (s := tsupport k) (fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy])]
  apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
  intro y _
  let T := fderiv ℝ (fun z => straightAverage p z (a-y)) x
  have d : ContDiff ℝ ∞ (fun z => straightAverage p z (a-y)) :=
    (straight_smooth hp).comp (contDiff_id.prodMk contDiff_const)
  have eq (j) : fderiv ℝ (fun z => f j z y) x (b j) = k y * T ((b.repr (a-y) j) • b j) := by
    unfold f
    rw [fderiv_const_mul (d.differentiable (by simp) _),smul_apply,smul_eq_mul,
      mul_assoc,map_smul,smul_eq_mul]
    rfl
  simp_rw [eq]
  rw [← Finset.mul_sum,← _root_.map_sum,b.sum_repr,show T (a-y) = _ from straight_derivative hp x (a-y),
    ← add_sub_assoc,mul_sub]

end QINilpotent.PaperII.Weak
