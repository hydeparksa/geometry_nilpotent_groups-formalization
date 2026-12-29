module

public import QINilpotent.PaperI.EstimateEnergy.TaylorMoment

/-! Derivatives in the observation variable do not use up moments in
the integration variable. This makes the order of cancellation free to
be chosen after the order of the seminorm. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

universe u
variable {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsFiniteMeasureOnCompacts ν]
    {T : L →L[ℝ] L} {k : L → ℝ} {M : ℝ} {n : ℕ}

private theorem first_parameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : L →L[ℝ] L) (hk : ContDiff ℝ ∞ k) {F : L × L → E} (hf : ContDiff ℝ ∞ F) :
    let P : ((L × L) →L[ℝ] E) →L[ℝ] L →L[ℝ] E := (ContinuousLinearMap.inl ℝ L L).precomp E
    ‖P‖ ≤ 1 ∧ fderiv ℝ (fun z => ∫ y in closedBall 0 1, k y • F (z,T y) ∂ν) =
      fun z => ∫ y in closedBall 0 1, k y • (P ∘ fderiv ℝ F) (z,T y) ∂ν := by
  intro P
  have sm : ContDiff ℝ ∞ (Function.uncurry (fun z y => k y • F (z,T y))) :=
    (hk.comp contDiff_snd).smul (hf.comp (contDiff_fst.prodMk (T.contDiff.comp contDiff_snd)))
  obtain ⟨_,eq⟩ := partial_parameter (μ := ν) sm (isCompact_closedBall (0 : L) 1)
  constructor
  · have le : ‖ContinuousLinearMap.inl ℝ L L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro x; simp [Prod.norm_def])
    refine P.opNorm_le_bound zero_le_one fun f => ?_
    rw [one_mul]
    exact (f.opNorm_comp_le (ContinuousLinearMap.inl ℝ L L)).trans
      (mul_le_of_le_one_right (norm_nonneg _) le)
  · apply eq.trans
    funext z
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact (((hf.differentiable (by simp) (z,T y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (T y) z))).const_smul (k y)).fderiv

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
private theorem partial_bound {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : L × L → E}
    (hf : ContDiff ℝ ∞ F) {P : ((L × L) →L[ℝ] E) →L[ℝ] E'} (hp : ‖P‖ ≤ 1)
    (j : ℕ) (x : L × L) :
    ‖iteratedFDeriv ℝ j (P ∘ fderiv ℝ F) x‖ ≤ ‖iteratedFDeriv ℝ (j+1) F x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  exact (P.norm_iteratedFDeriv_comp_left
    (hf.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).contDiffAt (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp)

private theorem taylor_jet_aux {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : L × L → E} (hf : ContDiff ℝ ∞ F)
    (hk : ContDiff ℝ ∞ k) (bound : ∀ y, ‖k y‖ ≤ 1)
    (cancel : ∀ p : L → ℂ, Poly (n+1) p → (∫ y in closedBall 0 1, k y • p y ∂ν) = 0)
    (small : ‖T‖ ≤ 1) (pos : 0 ≤ M) (z : L) (j : ℕ)
    (h : ∀ v ∈ closedBall (0 : L) 1, ‖iteratedFDeriv ℝ (n+1+j) F (z,v)‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun x => ∫ y in closedBall 0 1, k y • F (x,T y) ∂ν) z‖ ≤
      M * ‖T‖^(n+1) * ν.real (closedBall 0 1) := by
  induction j generalizing E with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact cancel_taylor (f := fun v => F (z,v)) (hf.comp (contDiff_const.prodMk contDiff_id))
      pos (fun v hv => (slice_jet hf z v _).trans (h v hv)) T small hk.continuous bound cancel
  | succ j ih =>
    obtain ⟨hp,eq⟩ := first_parameter (ν := ν) T hk hf
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact ih ((ContinuousLinearMap.contDiff _).comp (hf.fderiv_right (by simp)))
      (fun v hv => (partial_bound hf hp _ _).trans (h v hv))

/-- The order on the right is the sum of the Taylor order and the
derivative order. No derivative loss is charged to the test kernel. -/
theorem taylor_jet {F : L × L → ℝ} (hf : ContDiff ℝ ∞ F)
    (hk : ContDiff ℝ ∞ k) (bound : ∀ y, ‖k y‖ ≤ 1)
    (cancel : ∀ p : L → ℂ, Poly (n+1) p → (∫ y in closedBall 0 1, k y • p y ∂ν) = 0)
    (small : ‖T‖ ≤ 1) (pos : 0 ≤ M) (z : L) (j : ℕ)
    (h : ∀ v ∈ closedBall (0 : L) 1, ‖iteratedFDeriv ℝ (n+1+j) F (z,v)‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun x => ∫ y in closedBall 0 1, k y • F (x,T y) ∂ν) z‖ ≤
      M * ‖T‖^(n+1) * ν.real (closedBall 0 1) := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact cancel_taylor (f := fun v => F (z,v)) (hf.comp (contDiff_const.prodMk contDiff_id))
      pos (fun v hv => (slice_jet hf z v _).trans (h v hv)) T small hk.continuous bound cancel
  | succ j =>
    obtain ⟨hp,eq⟩ := first_parameter (ν := ν) T hk hf
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact taylor_jet_aux ((ContinuousLinearMap.contDiff _).comp (hf.fderiv_right (by simp)))
      hk bound cancel small pos z j (fun v hv => (partial_bound hf hp _ _).trans (h v hv))

end QINilpotent.PaperI.Estimates.Heat.Energy
