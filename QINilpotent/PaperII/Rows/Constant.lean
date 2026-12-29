module

public import QINilpotent.PaperII.Rows.Axes

/-! If all coordinate derivatives vanish weakly then every
smooth convolution is constant. Pass to the almost everywhere
limit to obtain a single scalar. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin d}
    {g : Fin d → E → ℝ} {ξ : E →L[ℝ] ℝ}
open Forms

theorem pair_derivative (ha : Bounded a) (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (z y : E)
    (t : DivFree μ a (fun _ => y)) : fderiv ℝ (pair μ χ a) z y = 0 := by
  let ψ := fun x => χ (x + z)
  have cp : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.addRight z)
  have sp : ContDiff ℝ ∞ ψ := hc.comp (contDiff_id.add contDiff_const)
  have e : pair μ ψ a = fun x => pair μ χ a (x + z) := by
    funext x
    unfold pair
    rw [← integral_add_right_eq_self (fun w => a (w - (x+z)) * χ w) z]
    simp [ψ]
  have h := pair_diff (μ := μ) ha sp cp y
  rw [t ψ sp cp,e] at h
  have g : HasFDerivAt (fun x => pair μ χ a (x+z)) (fderiv ℝ (pair μ χ a) z) 0 := by
    have d := (pair_smooth (μ := μ) ha hc hs).differentiable (by simp) (0+z)
    simpa using! d.hasFDerivAt.comp 0 ((hasFDerivAt_id _).add_const z)
  rwa [g.fderiv] at h

theorem pair_constant (ha : Bounded a)
    (t : ∀ i, DivFree μ a (fun _ => finBasis ℝ E i))
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (x y : E) :
    pair μ χ a x = pair μ χ a y := by
  apply is_const_of_fderiv_eq_zero ((pair_smooth ha hc hs).differentiable (by simp)) _ x y
  intro z
  apply ContinuousLinearMap.coe_injective
  exact (finBasis ℝ E).ext fun i => pair_derivative ha hc hs z _ (t i)

theorem ae_constant (ha : Bounded a)
    (t : ∀ i, DivFree μ a (fun _ => finBasis ℝ E i)) : ∃ c : ℝ, ∀ᵐ x ∂μ, a x = c := by
  let p n := (bump E n).normed μ
  have r : ∀ᶠ n in atTop, (bump E n).rOut ≤ 2 * (bump E n).rIn := by
    filter_upwards with n
    exact (mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)).symm.le
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => pair μ (p n) a (-x)) atTop (𝓝 (a x)) := by
    have m := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      shrink r (ha.reflect (μ := μ))
    filter_upwards [(Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae m] with x hx
    rw [neg_neg] at hx
    refine hx.congr' (Eventually.of_forall fun n => ?_)
    apply integral_congr_ae
    filter_upwards with z
    change p n z * a (-(-x-z)) = a (z - -x) * p n z
    rw [neg_sub,mul_comm]
  obtain ⟨x,hx⟩ := lim.exists
  refine ⟨a x,?_⟩
  filter_upwards [lim] with y hy
  exact tendsto_nhds_unique (hy.congr' (Eventually.of_forall fun n =>
    pair_constant (χ := p n) ha t (bump E n).contDiff_normed
      (bump E n).hasCompactSupport_normed (-y) (-x))) hx

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {u : E → V}

theorem constant_of_rows (hd : d < finrank ℝ E) (h : ApproximatesCoordinates μ u)
    (hu : LipschitzWith l u) (ha : Bounded a)
    (t : ∀ α : Form V d, weakClosed μ (fun x => a x •
      α.compContinuousLinearMap (fderiv ℝ u x))) : ∃ c : ℝ, ∀ᵐ x ∂μ, a x = c :=
  ae_constant ha (all_axes a hd (source_rows h hu ha t))

end QINilpotent.PaperII.Leaf
