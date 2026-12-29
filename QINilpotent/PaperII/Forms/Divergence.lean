module

public import QINilpotent.PaperII.Forms.Sum

/-! The two divergence identities have a common origin. Apply Stokes'
formula to the smooth means, then pass to the limit in each homogeneous
piece. Neither invertibility nor properness is needed at this stage. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Measure Set

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]
    {α : Form L n} {C : Chain L (n+1)} {F : G → G} {χ η : G → ℝ}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] {q : ℕ}

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] in
theorem smooth_sum (hC : Cycle e C) (hα : Closed e α) (hF : smoothMap e F)
    (hχ : smooth e χ) (hc : HasCompactSupport χ) (hη : smooth e η) :
    ∑ j ∈ Finset.range (c+1), (∫ x in tsupport χ,
      smoothValue e (piece H C α χ η j) F x ∂μ) = 0 := by
  have int (j : ℕ) (_ : j ∈ Finset.range (c+1)) :
      IntegrableOn (smoothValue e (piece H C α χ η j) F) (tsupport χ) μ :=
    ((coefficient_cont H C α hχ hη _).comp (continuous_id.prodMk
      (hF.continuous.prodMk (hF.smooth_jacobian H.smooth).continuous))).continuousOn.integrableOn_compact hc
  rw [← integral_finsetSum _ int]
  simp only [smoothValue,coefficient_sum H]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => coefficient_off e C α χ η _ _ hx _)]
  exact smooth_boundary H μ hC hα hF hχ hc hη

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem higher_piece (wC : chainWeight e D (q+1) C) (wα : formWeight e D q α)
    (hf : LocallyLipschitz F) (χ η : G → ℝ) {j : ℕ} (hj : j ≠ 0) (x : G) :
    gradedValue e D (piece H C α χ η j) F x = 0 :=
  (coefficient_weight H wC wα χ η j).zero (by omega)
    (fun v => (H.pansu_graded hf x (r := 2) (by norm_num) v).symm) x (F x)

theorem divergence (hC : Cycle e C) (hα : Closed e α)
    (wC : chainWeight e D (q+1) C) (wα : formWeight e D q α)
    (hf : LocallyLipschitz F) (hχ : smooth e χ) (hc : HasCompactSupport χ) (hη : smooth e η) :
    (∫ x, gradedValue e D (piece H C α χ η 0) F x ∂μ) = 0 := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  let I (r : ℝ) (j : ℕ) := ∫ x in tsupport χ,
    smoothValue e (piece H C α χ η j) (φ.mean H F r) x ∂μ
  let J (j : ℕ) := ∫ x in tsupport χ, gradedValue e D (piece H C α χ η j) F x ∂μ
  have lim (j : ℕ) (_ : j ∈ Finset.range (c+1)) :
      Tendsto (fun r => I r j) (𝓝[>] 0) (𝓝 (J j)) :=
    φ.integral_limit H (coefficient_weight H wC wα χ η j) (Nat.le_add_right _ _)
      (coefficient_cont H C α hχ hη _) hf hc
  have zero : ∑ j ∈ Finset.range (c+1), J j = 0 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ lim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (smooth_sum H μ hC hα (φ.smooth_at_scale H hf.continuous hr) hχ hc hη).symm
  have high (j : ℕ) (_ : j ∈ Finset.range (c+1)) (hj : j ≠ 0) : J j = 0 := by
    simp only [J,higher_piece H wC wα hf χ η hj,integral_zero]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) high] at zero
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) ?_).symm zero
  exact fun x hx => coefficient_off e C α χ η _ _ hx _

end QINilpotent.PaperII.Forms
