module

public import QINilpotent.PaperI.EstimateEnergy.Seminorm

/-! Compact tests concentrate in the unit ball at polynomial cost.
The vanishing moments after arbitrary translations survive the change
of scale because each dilation is a group automorphism. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] (A : GradedScale e)

theorem eventual_growth :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ‖A.act R‖ ≤ R^d := by
  let c (j : Fin (finrank ℝ L)) :=
    ‖(A.basis.coord j).toContinuousLinearMap‖ * ‖A.basis j‖
  let d := Finset.univ.sup A.weight
  refine ⟨d+1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (∑ j, c j)] with R hR h
  apply (A.act R).opNorm_le_bound (by positivity)
  intro x
  rw [A.expansion]
  apply (norm_sum_le _ _).trans
  rw [pow_succ']
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ R^d)) (norm_nonneg x))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hR) _)]
  have he : R ^ A.weight j ≤ R^d := pow_le_pow_right₀ hR (Finset.le_sup hj)
  apply (mul_le_mul ((A.basis.coord j).toContinuousLinearMap.le_opNorm x)
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity) (by positivity)).trans
  unfold c
  exact le_of_eq (by ring)

variable [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsAddHaarMeasure ν]
    {φ ψ : Kernel e} {m b : ℕ} {R : ℝ}

theorem compressed_centred (hr : 0 < R) (h : Centred ν m φ)
    (eq : asSchwartz ψ = A.push (inv_pos.mpr hr) (asSchwartz φ)) :
    Centred ν m ψ := by
  intro x y inv p hp
  have pm : Poly m (fun u => p (A.act R⁻¹ u)) := by
    clear h
    induction hp with
    | zero => exact .zero _
    | const => exact .const _ _
    | add _ _ h k => exact .add h k
    | mul l _ h => exact .mul (l.comp (A.act R⁻¹).toLinearMap) h
  simp_rw [← asSchwartz_apply ψ,eq]
  rw [A.integral_push ν]
  have H := h (A.act R x) (A.act R y) inv _ pm
  cases inv <;> simpa only [Bool.false_eq_true,↓reduceIte,A.product,A.cancel hr.ne',map_neg,asSchwartz_apply]
    using H

/-- Uniform in the initial compact support and all kernels in the given
test class. The exponent is independent of the moment conditions. -/
theorem compress {K : Set L} (hK : IsCompact K) (b : ℕ) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ hr : 0 < R, ∀ {m : ℕ} {φ : Kernel e},
      Supported K φ → Centred ν m φ → SmallTest b 1 φ →
      ∃ ψ : Kernel e, asSchwartz ψ = A.push (inv_pos.mpr hr) (asSchwartz φ) ∧
        Supported (closedBall 0 1) ψ ∧ Centred ν m ψ ∧ SmallTest b (R^d) ψ := by
  obtain ⟨a,upper⟩ := eventual_growth A
  obtain ⟨D,hD,lower⟩ := A.lower
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨A.dim+a*b,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (D*M),upper]
    with R hR hlarge hi hr m φ hs hm hb
  let f := A.push (inv_pos.mpr hr) (asSchwartz φ)
  have eq : (f : L → ℝ) = fun x => R^A.dim • value φ (A.act R x) := by
    funext x
    rw [A.push_inv hr]
    rfl
  have supp : tsupport (f : L → ℝ) ⊆ closedBall 0 1 := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have mem : A.act R x ∈ Function.support (value φ) := by
      intro hx'
      exact hx (by rw [eq]; dsimp only; rw [hx',smul_zero])
    have bd : ‖A.act R x‖ ≤ M := hM _ (hs (subset_closure mem))
    rw [mem_closedBall,dist_zero_right]
    apply le_of_mul_le_mul_left _ hr
    rw [mul_one]
    exact (lower _ hR x).trans ((mul_le_mul_of_nonneg_left bd (zero_le_one.trans hD)).trans hlarge)
  have hc : HasCompactSupport (f : L → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  let ψ : Kernel e := ofChart f f.smooth' hc (by simp)
  have he : value ψ = (f : L → ℝ) := funext fun _ => value_ofChart _ _ _ _
  have heq : asSchwartz ψ = f := by ext x; rw [asSchwartz_apply,he]
  refine ⟨ψ,heq,by rwa [Supported,he],compressed_centred A ν hr hm heq,?_⟩
  intro j hj x
  rw [he,eq,jet_smul (g := fun x => value φ (A.act R x))
    ((value_smooth φ).comp (A.act R).contDiff),abs_of_pos (pow_pos hr _),pow_add,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hr _).le
  apply (jet_linear (value_smooth φ) (A.act R) x j).trans
  exact (mul_le_of_le_one_left (by positivity) (hb j hj _)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hi _).trans (pow_le_pow_right₀ (one_le_pow₀ hR) hj))

end QINilpotent.PaperI.Estimates.Heat.Energy
