module

public import QINilpotent.PaperII.Degree.Invariance

/-! A graded automorphism has degree equal to the sign of its
determinant on the full algebra. The absolute value comes only from
change of variables in the additive Haar integral. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    {A : G →* G} {a b : ℝ} {K : NNReal}

omit [IsTopologicalGroup G] in
theorem hasDegree.unique (ha : hasDegree μ e D F a) (hb : hasDegree μ e D F b) : a = b := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  simpa only [φ.mass,mul_one] using (ha φ.test).symm.trans (hb φ.test)

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem linear_bijective (e : ExpChart G L) (ha : Continuous A) (hi : Function.Bijective A) :
    Function.Bijective (e.logHom e A ha) := by
  constructor
  · intro x y he
    exact e.exp.injective (hi.1 (by simpa only [e.exp_logHom] using congrArg e.exp he))
  · intro y
    obtain ⟨g,hg⟩ := hi.2 (e.exp y)
    exact ⟨e.exp.symm g,e.exp.injective (by rw [e.exp_logHom,e.exp.apply_symm_apply,hg])⟩

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem det_ne (e : ExpChart G L) (ha : Continuous A) (hi : Function.Bijective A) :
    (e.logHom e A ha).det ≠ 0 :=
  mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    (not_not.mpr (LinearMap.ker_eq_bot.mpr (linear_bijective e ha hi).1))

omit [MeasurableSpace G] [BorelSpace G] in
include H in
theorem pansu_hom [IsIsometricSMul G G] [LocallyCompactSpace G]
    (ha : LipschitzWith K A) (x : G) : pansu e D A x = e.logHom e A ha.continuous := by
  obtain ⟨_,lift⟩ := H.hom_lift ha
  have lim : limitAt D A x A := by
    intro u
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [PaperII.rescale,map_mul A,inv_mul_cancel_left,H.hom_graded lift r hr,MulEquiv.symm_apply_apply]
  exact lim.pansu_eq ha.continuous e

include H in
theorem degree_linear [IsIsometricSMul G G] [LocallyCompactSpace G]
    (ha : LipschitzWith K A) (hi : Function.Bijective A) :
    let d := (e.logHom e A ha.continuous).det
    hasDegree μ e D A (d / |d|) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  let T := e.logHom e A ha.continuous
  obtain ⟨inj,sur⟩ := linear_bijective e ha.continuous hi
  intro d η
  have hd : d ≠ 0 := det_ne e ha.continuous hi
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := T) (f' := fun _ => T)
    (μ.map e.exp.symm) MeasurableSet.univ
    (fun _ _ => T.hasFDerivAt.hasFDerivWithinAt) inj.injOn (value η)
  rw [image_univ,sur.range_eq,setIntegral_univ,setIntegral_univ] at eq
  have im : (∫ x, η.val x ∂μ) = ∫ y, |d| * η.val (A (e.exp y)) ∂μ.map e.exp.symm := by
    rw [integral_chart μ e]
    simpa only [T,value,e.exp_logHom,smul_eq_mul] using! eq
  rw [signedIntegral,integral_chart μ e,im,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [signed,pansu_hom H ha,← mul_assoc,div_mul_cancel₀ _ (abs_ne_zero.mpr hd),mul_comm]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsHaarMeasure μ] [BorelSpace G] in
theorem degree_id (e : ExpChart G L) (D : Dilations G) :
    hasDegree μ e D (id : G → G) 1 := by
  intro η
  have ha : Continuous (MonoidHom.id G) := continuous_id
  have eq (x : G) : pansu e D id x = ContinuousLinearMap.id ℝ L := by
    have lim : limitAt D id x (MonoidHom.id G) := by
      intro y
      simp [PaperII.rescale]
    rw [lim.pansu_eq ha]
    ext y
    simp [e.logHom_apply]
  have h1 : (ContinuousLinearMap.id ℝ L).det = 1 := LinearMap.det_id
  simp only [signedIntegral,signed,eq,h1,mul_one,id_eq,one_mul]

end QINilpotent.PaperII.Degree
