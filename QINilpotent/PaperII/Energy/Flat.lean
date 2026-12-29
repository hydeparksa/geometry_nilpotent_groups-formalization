module

public import QINilpotent.PaperII.Energy.Restrictions
public import QINilpotent.PaperII.Shared.LineIntegration

/-! A vanishing horizontal error gives equality on almost every
parallel line. Continuity and generation then give a single translation. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem offset_deriv {x : G} {t : ℝ} (v : V)
    (hx : pansuAt D F (x * e.exp (t • i v))) :
    HasDerivAt (Stratified.along e (i v) (H.offset F) x)
      ((H.pansuBlock F (x * e.exp (t • i v)) - (LinearMap.id : V →ₗ[ℝ] V)) v) t := by
  have a : HasDerivAt (Stratified.along e (i v) (H.horizontal.p ∘ F) x)
      (H.pansuBlock F (x * e.exp (t • i v)) v) t := by
    have d := H.block_deriv hx v
    rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
    simpa only [Stratified.along,zero_add,zero_smul,e.zero,mul_one,mul_assoc,← e.line] using d
  have b : HasDerivAt (Stratified.along e (i v) H.horizontal.p x) v t := by
    have eq : Stratified.along e (i v) H.horizontal.p x =
        fun s : ℝ => H.horizontal.p x + s • v := by
      funext s
      rw [Stratified.along,H.horizontal.add,← i.map_smul]
      exact congrArg _ (H.horizontal.proj _)
    rw [eq]
    simpa using (((hasDerivAt_id' t).smul_const v).const_add (H.horizontal.p x))
  exact a.sub b

theorem translation_of_identity (hf : LipschitzWith K F)
    (h : ∀ᵐ x ∂μ, H.pansuBlock F x = LinearMap.id) : ∃ z, ∀ x, F x = z * x := by
  obtain ⟨P,l⟩ := H.horizontal.proj_lip
  have hu : LipschitzWith _ (H.offset F) := (l.comp hf).sub l
  have inv (v : V) (x : G) : H.offset F (x * H.horizontal.lift v) = H.offset F x := by
    have par := parallel_ae (show Measurable (fun t : ℝ => e.exp (t • i v)) from
      (e.exp.continuous.comp (continuous_id.smul continuous_const)).measurable)
      ((H.ae_pansu μ hf.locallyLipschitz).and h)
    have cl := isClosed_eq (hu.continuous.comp
      (continuous_id.mul (continuous_const (y := H.horizontal.lift v)))) hu.continuous
    apply closure_minimal _ cl ((dense_of_ae par) x)
    intro y hy
    let a := Stratified.along e (i v) (H.offset F) y
    have d : ∀ᵐ t : ℝ, HasDerivAt a (0 : V) t := by
      filter_upwards [hy] with t ht
      simpa only [ht.2,sub_self,LinearMap.zero_apply] using offset_deriv H v ht.1
    obtain ⟨R,ll⟩ := path_lip H.horizontal y v
    have la : LipschitzWith ((P*K+P)*R) a := by
      simpa only [a,Stratified.along,path,Horizontal.lift,map_smul,Function.comp_def] using! hu.comp ll
    have eq := line_integral (t := 1) la.lipschitzOnWith.absolutelyContinuousOnInterval
      (continuous_const (y := (0 : V))) d
    change H.offset F (y * H.horizontal.lift v) = H.offset F y
    simpa [a,Stratified.along,e.zero,Horizontal.lift,sub_eq_zero] using! eq
  have eq (x : G) : H.horizontal.p (F x) = H.horizontal.p (F 1 * x) := by
    rw [H.horizontal.add,← sub_eq_iff_eq_add]
    simpa only [Stratified.offset,H.horizontal.one,sub_zero] using H.generates.constant inv x
  exact ⟨F 1, fun x => congrFun
    (H.map_unique hf (isometry_mul_left (F 1)).lipschitzWith (mul_one _).symm eq) x⟩

end QINilpotent.PaperII.Energy
