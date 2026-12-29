module

public import QINilpotent.PaperII.Polynomial.Weighted
public import QINilpotent.PaperII.Kernel.Rescale
public import QINilpotent.PaperII.Shared.PolynomialRays

/-! The integral of a chart polynomial against a rescaled test is a polynomial in the scale, with constant term given by the value at zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak
variable {G L V : Type*}
    [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {p q : L → ℂ} {n a : ℕ}

omit [FiniteDimensional ℝ L] in
theorem scale_zero (h : Scales e D a 0 p) (b : Continuous p) (x : L) :
    p 0 = (0:ℝ)^a • p x := by
  refine tendsto_nhds_unique ((b.tendsto 0).comp (shrink e D x)) ?_
  have t := ((tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).pow a).smul (tendsto_const_nhds (x := p x))
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa only [pow_zero,one_smul] using! (h r hr x).symm

omit [FiniteDimensional ℝ L] in
theorem scale_nonneg (h : Scales e D a 0 p) (b : Continuous p) {r : ℝ} (t : 0 ≤ r) (x : L) :
    p (D.linear e r x) = r^a • p x := by
  rcases t.eq_or_lt with rfl | l
  · simpa only [Dilations.linear,lt_self_iff_false,dite_false]
      using! scale_zero h b x
  simpa only [pow_zero,one_smul] using h r l x

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

omit [FiniteDimensional ℝ L] in
theorem weighted_integral (φ : Kernel e) (h : Weighted e D n p) :
    Continuous p ∧ ∃ c : ℕ → ℂ, ∀ r : ℝ, 0 ≤ r →
      (∫ x, value φ x • p (D.linear e r x) ∂ν) =
        ∑ j ∈ Finset.range (n+1), (r^j) • c j := by
  classical
  induction h with
  | zero => exact ⟨continuous_const,fun _ => 0,fun _ _ => by simp⟩
  | @piece a p t b s =>
    refine ⟨b.continuous,fun j => if j = a then ∫ x, value φ x • p x ∂ν else 0,fun r h => ?_⟩
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr t)) ?_]
    simp only [↓reduceIte]
    · rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun x => by
        dsimp only
        rw [scale_nonneg s b.continuous h,smul_comm])
    · intro j _ m
      simp only [m,↓reduceIte,smul_zero]
  | @add p q _ _ l m =>
    obtain ⟨a,u,b⟩ := l
    obtain ⟨d,v,f⟩ := m
    refine ⟨a.add d,fun j => u j + v j,fun r t => ?_⟩
    simp only [smul_add,Finset.sum_add_distrib,← b r t,← f r t]
    exact integral_add (pairing_integrable ν φ (a.comp (D.linear e r).continuous))
      (pairing_integrable ν φ (d.comp (D.linear e r).continuous))

end QINilpotent.PaperII.Short
