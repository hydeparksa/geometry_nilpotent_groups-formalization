module

public import QINilpotent.PaperI.ScaleMoments.Bound

/-! A common input exponent for both arguments of a polynomial operation. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] in
theorem lp_pair {u : Ω → E} {v : Ω → F} (hu : HasMoments μ u) (hv : HasMoments μ v)
    (hp : 1 ≤ p) (ht : p ≠ ∞) {R : ℝ} (a : lpNorm u p μ ≤ R) (b : lpNorm v p μ ≤ R) :
    lpNorm (fun ω => (u ω,v ω)) p μ ≤
      ‖ContinuousLinearMap.inl ℝ E F‖ * R + ‖ContinuousLinearMap.inr ℝ E F‖ * R := by
  let i := ContinuousLinearMap.inl ℝ E F
  let j := ContinuousLinearMap.inr ℝ E F
  have hh : (fun ω => (u ω,v ω)) = (fun ω => i (u ω)) + (fun ω => j (v ω)) := by
    funext ω
    simp [i,j]
  rw [hh]
  exact (lpNorm_add_le ((hu.clm i) _ ht) hp).trans
    (add_le_add ((lp_clm hu i ht).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _)))
      ((lp_clm hv j ht).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))))

theorem two_bound (μ : Measure Ω) [IsProbabilityMeasure μ] [FiniteDimensional ℝ F]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : E × F → Z} (hA : PolynomialMap A) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    ∃ q, 1 ≤ q ∧ q ≠ ∞ ∧ ∀ R : ℝ, ∃ M : ℝ,
      ∀ (u : Ω → E) (v : Ω → F), HasMoments μ u → HasMoments μ v →
        lpNorm u q μ ≤ R → lpNorm v q μ ≤ R → lpNorm (fun ω => A (u ω,v ω)) p μ ≤ M := by
  obtain ⟨q,hq,tq,bq⟩ := poly_bound μ hA hp ht
  refine ⟨q,hq,tq,fun R => ?_⟩
  obtain ⟨M,hM⟩ := bq (‖ContinuousLinearMap.inl ℝ E F‖ * R +
    ‖ContinuousLinearMap.inr ℝ E F‖ * R)
  exact ⟨M,fun _ _ hu hv a b => hM _ (hu.pair hv) (lp_pair hu hv hq tq a b)⟩

end QINilpotent.PaperI.Scaling
