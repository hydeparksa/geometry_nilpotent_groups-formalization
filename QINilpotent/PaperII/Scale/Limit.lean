module

public import QINilpotent.PaperII.Scale.Rate

/-! Both terms in the integrated remainder converge. The linear
term is a continuous coefficient independent of the differential,
so it is covered by the same equal-weight convergence theorem. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Forms Weak
open Energy
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {K : ℝ≥0} {B : G ≃ G}
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P)
    {ζ : Kernel e} (hz : Energy.Cut e 1 2 ζ)
    {R S : ℝ} (hw : Energy.Window φ D R) (hR : 0 ≤ R) (hS : 0 ≤ S)

noncomputable def testIntegral (μ : Measure G) (D : Dilations G) (ζ : Kernel e)
    (P : (L →L[ℝ] L) → ℝ) (F : G → G) :=
  ∫ x, ζ.val x * P (pansu e D F x) ∂μ

theorem limit_support {Y : G × G × (L →L[ℝ] L) → ℝ} (hy : pullbackWeight e D 0 0 Y)
    (cy : Continuous Y) (hf : LocallyLipschitz F) {A : Set G} (ha : IsCompact A)
    (hs : ∀ x ∉ A, ∀ y J, Y (x,y,J) = 0) :
    Tendsto (fun r => ∫ x, smoothValue e Y (φ.mean H F r) x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, gradedValue e D Y F x ∂μ)) := by
  have eq (r : ℝ) : (∫ x in A, smoothValue e Y (φ.mean H F r) x ∂μ) =
      ∫ x, smoothValue e Y (φ.mean H F r) x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hs x hx _ _
  have g : (∫ x in A, gradedValue e D Y F x ∂μ) = ∫ x, gradedValue e D Y F x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hs x hx _ _
  simpa only [eq,g] using! φ.integral_limit H hy le_rfl cy hf ha

include hp in
theorem remainder_limit (ζ : Kernel e) (hf : LocallyLipschitz F) :
    Tendsto (fun r => remainder μ ζ P (φ.mean H F r)) (𝓝[>] 0)
      (𝓝 (testIntegral μ D ζ P F + linearTerm μ ζ P (Stratified.displacement e F))) := by
  let a := fderiv ℝ P (ContinuousLinearMap.id ℝ L)
  let Y := fun p : G × G × (L →L[ℝ] L) => ζ.val p.1 * P p.2.2
  let Z := fun p : G × G × (L →L[ℝ] L) =>
    a ((Weak.gradient e ζ.val p.1).smulRight (e.exp.symm (p.1⁻¹ * p.2.1)))
  have hy : pullbackWeight e D 0 0 Y := by
    intro r hr A B h x y
    simp only [Y,hp.scale hr h]
  have cy : Continuous Y :=
    ((test_cont ζ).comp continuous_fst).mul (hp.smooth.continuous.comp continuous_snd.snd)
  have cz : Continuous Z :=
    a.continuous.comp (isBoundedBilinearMap_smulRight.continuous.comp
      ((((test_smooth ζ).gradient H.smooth).continuous.comp continuous_fst).prodMk
        (e.exp.symm.continuous.comp (continuous_fst.inv.mul continuous_snd.fst))))
  exact (limit_support φ H hy cy hf (test_compact ζ)
    (fun x hx y J => by simp [Y,image_eq_zero_of_notMem_tsupport hx])).add
    (limit_support φ H (Y := Z) (fun _ _ _ _ _ _ _ => rfl) cz hf (test_compact ζ)
      (fun x hx y J => by simp [Z,flux_off ζ x hx]))

end QINilpotent.PaperII.Cartan
