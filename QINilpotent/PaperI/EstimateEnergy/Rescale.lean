module

public import QINilpotent.PaperI.EstimateEnergy.Seminorm
public import QINilpotent.PaperI.EstimateEnergy.Absorb

/-! Returning from a small ball on a larger scale to the original unit
ball costs the normalisation and the square root of the volume factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsAddHaarMeasure ν]
    (A : GradedScale e) {q α : ℝ} {hq : 1 < q}
    {Ω : Type*} {W : Raw L Ω}

omit [IsTopologicalGroup G] [MeasurableSpace L] [BorelSpace L] in
theorem inner_ball (hq : 1 < q) {l : ℕ} (hl : 0 < l) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i : ℕ in atTop, A.act (q^(l*i))⁻¹ '' closedBall (0 : L) 1 ⊆ closedBall 0 r := by
  obtain ⟨D,hD,lower⟩ := A.lower
  have large := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hq hl.ne')
  filter_upwards [large.eventually (eventually_ge_atTop (D/r))] with i hi
  rw [← pow_mul] at hi
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  have pos := pow_pos (zero_lt_one.trans hq) (l*i)
  have bound := lower (q^(l*i)) (one_le_pow₀ hq.le) (A.act (q^(l*i))⁻¹ x)
  rw [A.inverse pos.ne'] at bound
  exact le_of_mul_le_mul_left (bound.trans
    ((mul_le_of_le_one_right (zero_le_one.trans hD) hx).trans ((div_le_iff₀ hr).mp hi))) pos

/-- The factor on the right is exact. The inequality only enlarges the
image of the unit ball to the chosen inner ball. -/
theorem localNorm_scale (ha : 0 < α) (scale : ExactScale A hq α W)
    (n j : ℕ) (ω : Ω) (K : 𝓢(L,ℝ)) {r : ℝ}
    (sub : A.act (q^j)⁻¹ '' closedBall (0 : L) 1 ⊆ closedBall 0 r) :
    localNorm ν (leftSmooth C K (W n ω)) ≤
      (α * Real.sqrt (q^A.dim))^j * Real.sqrt
        (∫ x in closedBall 0 r, (leftSmooth C (A.push (inv_pos.mpr
          (pow_pos (zero_lt_one.trans hq) j)) K) (W (n+j) ω) x)^2 ∂ν) := by
  have pos := pow_pos (zero_lt_one.trans hq) j
  let u := leftSmooth C K (W n ω)
  let v := leftSmooth C (A.push (inv_pos.mpr pos) K) (W (n+j) ω)
  let U := A.act (q^j)⁻¹ '' closedBall (0 : L) 1
  have hU : IsCompact U := (isCompact_closedBall _ _).image (A.act _).continuous
  have exactBall : A.act (q^j) '' U = closedBall (0 : L) 1 := by
    unfold U
    rw [Set.image_image]
    simp only [A.inverse pos.ne', Set.image_id']
  have law (x : L) : u (A.act (q^j) x) = α^j * v x := by
    unfold u v
    rw [leftSmooth_scale C A scale n j ω K,A.cancel pos.ne']
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := A.act (q^j))
    (f' := fun _ => A.act (q^j)) ν hU.measurableSet
    (fun _ _ => (A.act _).hasFDerivAt.hasFDerivWithinAt)
    (show Function.Injective (A.act (q^j)) from (A.equiv pos.ne').injective).injOn
    (fun x => (u x)^2)
  rw [exactBall] at eq
  simp only [A.det,abs_of_pos (pow_pos pos _),smul_eq_mul,law,mul_pow,integral_const_mul] at eq
  have sq : (q^j)^A.dim * ((α^j)^2 * ∫ x in U, v x ^ 2 ∂ν) =
      ((α * Real.sqrt (q^A.dim))^j)^2 * ∫ x in U, v x ^ 2 ∂ν := by
    rw [mul_pow α,mul_pow _ _ 2, ← pow_mul (Real.sqrt (q^A.dim)) j 2,Nat.mul_comm j 2,pow_mul,
      Real.sq_sqrt (pow_nonneg (zero_lt_one.trans hq).le _),← pow_mul q, Nat.mul_comm j,
      pow_mul]
    ring
  have cv : Continuous v := leftSmooth_continuous C _ _
  have le := setIntegral_mono_set
    (μ := ν) ((cv.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r))
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall sub)
  change Real.sqrt (∫ x in closedBall 0 1, (u x)^2 ∂ν) ≤ _
  rw [eq,sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) (by positivity)

open Scaling

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ}

/-- It suffices to obtain arbitrary decay in the *smoothed* estimate
on a fixed inner ball. The known residual can be charged at any finite
cost depending on the scale. Both radii are fixed before the choice of
derivative and cancellation orders. -/
theorem localSize_square (ha : 0 < α) (scale : ExactScale A hq α W)
    (order : FixedOrder μ W) (hB : Square μ B)
    {l : ℕ} (hl : 0 < l) {r : ℝ} (hr : 0 < r)
    (inner : ∀ d s : ℕ, ∃ b ≥ d, ∃ (m : ℕ) (N : ℝ), 0 ≤ N ∧
      ∀ᶠ i : ℕ in atTop, ∃ J : ℝ, ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ K : Kernel e, UnitTest ν b m K →
        Real.sqrt (∫ x in closedBall 0 r, (leftSmooth C
          (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) (l*i))) (asSchwartz K))
          (W (n+l*i) ω) x)^2 ∂ν) ≤
          (N / (q^i)^s) * localSize ν C b m (W (n+l*i) ω) + J * |B (n+l*i) ω|) :
    ∃ (b m : ℕ) (F : ℕ → Ω → ℝ), Square μ F ∧ ∀ᵐ ω ∂μ, ∀ n,
      localSize ν C b m (W n ω) ≤ F n ω ∧ ∀ K : Kernel e, UnitTest ν b m K →
        localNorm ν (leftSmooth C (asSchwartz K) (W n ω)) ≤ F n ω := by
  let G := α * Real.sqrt (q^A.dim)
  have hG : 0 ≤ G := mul_nonneg ha.le (Real.sqrt_nonneg _)
  obtain ⟨d,D,hD,growth⟩ := localSize_growth ν C ha scale order
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((G*D)^l) hq
  obtain ⟨b,hb,m,N,hN,hinner⟩ := inner d s
  let U := fun n ω => localSize ν C b m (W n ω)
  have hU : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, U n ω ≤ M * D^n := by
    filter_upwards [growth] with ω hω
    obtain ⟨M,hM⟩ := hω
    exact ⟨M,fun n => (hM b hb m n).1⟩
  have step : ∀ᶠ i : ℕ in atTop, ∃ J : ℝ, ∀ᵐ ω ∂μ, ∀ n,
      U n ω ≤ (N * G^(l*i) / (q^i)^s) * U (n+l*i) ω + J * |B (n+l*i) ω| := by
    filter_upwards [inner_ball A hq hl hr,hinner] with i hi hi'
    obtain ⟨J,hJ⟩ := hi'
    refine ⟨G^(l*i)*J,?_⟩
    filter_upwards [hJ] with ω hω n
    refine (localSize_bounds ν C (b := b) (m := m) (W := W n ω) ?_).1
    intro K hK
    apply (localNorm_scale C ν A ha scale n (l*i) ω (asSchwartz K) hi).trans
    apply (mul_le_mul_of_nonneg_left (hω n K hK) (pow_nonneg hG (l*i))).trans
    change G^(l*i) * ((N / (q^i)^s) * U (n+l*i) ω + J * |B (n+l*i) ω|) ≤ _
    exact le_of_eq (by ring)
  obtain ⟨F,hF,le⟩ := large_scale hB hD hq hG hN hs hU step
  refine ⟨b,m,F,hF,?_⟩
  filter_upwards [growth,le] with ω hω h n
  obtain ⟨_,hg⟩ := hω
  exact ⟨h n,fun K hK => ((hg b hb m n).2 K hK).trans (h n)⟩

end QINilpotent.PaperI.Estimates.Heat.Energy
