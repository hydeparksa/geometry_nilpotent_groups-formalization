module

public import QINilpotent.PaperII.Shared.ParallelLines
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Haar measure distortion in Paper II §2. Choose one dilation large enough to
absorb both the Lipschitz bound and the factor in the covering lemma.
The pullback of Haar measure under this dilation is again Haar. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Metric Set NNReal

variable {G : Type*} [Group G] [MetricSpace G] (D : Dilations G)

theorem Dilations.continuous {r : ℝ} (hr : 0 < r) : Continuous (D.δ r) := by
  have lip : LipschitzWith ⟨r, hr.le⟩ (D.δ r) :=
    LipschitzWith.of_dist_le_mul fun x y => (D.scale hr x y).le
  exact lip.continuous

theorem Dilations.symm_continuous {r : ℝ} (hr : 0 < r) : Continuous (D.δ r).symm := by
  suffices LipschitzWith ⟨r⁻¹, by positivity⟩ (D.δ r).symm from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := D.scale hr ((D.δ r).symm x) ((D.δ r).symm y)
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h
  change _ ≤ r⁻¹ * dist x y
  rw [h, inv_mul_cancel_left₀ hr.ne']

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ : Measure G) [IsHaarMeasure μ]

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem Dilations.ball_measure {R : ℝ} (hR : 0 < R) (x y : G) (r : ℝ) :
    μ (ball y (R*r)) = (μ.map (D.δ R).symm) (ball x r) := by
  rw [Measure.map_apply (D.symm_continuous hR).measurable measurableSet_ball,
    ← measure_preimage_mul μ (y * (D.δ R x)⁻¹)]
  congr 1
  ext z
  change dist (y * (D.δ R x)⁻¹ * z) y < R*r ↔ dist ((D.δ R).symm z) x < r
  have h := D.scale hR ((D.δ R).symm z) x
  rw [MulEquiv.apply_symm_apply] at h
  have d : dist (y * (D.δ R x)⁻¹ * z) y = dist z (D.δ R x) := by
    simpa [mul_assoc] using dist_mul_left (y * (D.δ R x)⁻¹) z (D.δ R x)
  rw [d, h, mul_lt_mul_iff_right₀ hR]

include D in
theorem lipschitz_volume (K : ℝ≥0) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ {F : G → G} {s : Set G},
      LipschitzOnWith K F s → μ (F '' s) ≤ (a : ENNReal) * μ s := by
  let k := K + 1
  have kp : 0 < k := by unfold k; positivity
  let R := (k : ℝ) * 4
  have hR : 0 < R := by unfold R; positivity
  let ν := μ.map (D.δ R).symm
  have : IsHaarMeasure ν := (D.δ R).symm.isHaarMeasure_map μ
    (D.symm_continuous hR) (D.continuous hR)
  let a := haarScalarFactor ν μ
  have eq : ν = (a : ENNReal) • μ := isMulLeftInvariant_eq_smul _ _
  refine ⟨a,haarScalarFactor_pos_of_isHaarMeasure _ _,fun {F s} hf => ?_⟩
  have fk : LipschitzOnWith k F s := hf.weaken le_self_add
  rw [← smul_eq_mul,← smul_apply,← eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨U,hu,op,small⟩ := s.exists_isOpen_le_add ν (ENNReal.coe_pos.mpr hε).ne'
  have balls : ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ball x r ⊆ U := by
    intro x hx
    obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp op x (hu hx)
    exact ⟨min r 1, by positivity, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  choose! r pos bd inc using balls
  obtain ⟨u,us,disj,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    s id r 1 bd 4 (by norm_num)
  have ct := disj.countable_of_isOpen (fun _ _ => isOpen_ball)
    fun x hx => ⟨x, mem_ball_self (pos x (us hx))⟩
  have incl : F '' s ⊆ ⋃ x ∈ u, ball (F x) (R * r x) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,b⟩ := cover y hy
    refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
    unfold R
    rw [mul_assoc]
    exact (fk.dist_le_mul y hy x (us hx)).trans_lt (mul_lt_mul_of_pos_left
      (mem_ball.mp (b (mem_ball_self (pos y hy)))) (NNReal.coe_pos.mpr kp))
  calc
    _ ≤ _ := measure_mono incl
    _ ≤ ∑' x : u, μ (ball (F x) (R * r x)) := measure_biUnion_le μ ct _
    _ = ∑' x : u, ν (ball x (r x)) := by
      exact tsum_congr fun x => D.ball_measure μ hR x (F x) (r x)
    _ = ν (⋃ x ∈ u, ball x (r x)) :=
      (measure_biUnion ct disj (fun _ _ => measurableSet_ball)).symm
    _ ≤ ν U := measure_mono (iUnion₂_subset fun x hx => inc x (us hx))
    _ ≤ _ := small

include D in
theorem lipschitzOn_null {K : ℝ≥0} {F : G → G} {s : Set G} (hf : LipschitzOnWith K F s)
    (hs : μ s = 0) : μ (F '' s) = 0 := by
  obtain ⟨_,_,u⟩ := lipschitz_volume D μ K
  exact nonpos_iff_eq_zero.mp (by simpa only [hs,mul_zero] using u hf)

include D in
theorem lipschitz_null {K : ℝ≥0} {F : G → G} (hf : LipschitzWith K F)
    {s : Set G} (hs : μ s = 0) : μ (F '' s) = 0 :=
  lipschitzOn_null D μ hf.lipschitzOnWith hs

include D in
theorem inverse_quasi {B : G ≃ G} {K J : ℝ≥0} (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) : QuasiMeasurePreserving B.symm μ μ := by
  have hm := hi.continuous.measurable
  refine ⟨hm.aemeasurable, AbsolutelyContinuous.mk fun s ms hs => ?_⟩
  rw [Measure.map_apply hm ms]
  have eq : B.symm ⁻¹' s = B '' s := by
    ext y
    exact ⟨fun h => ⟨B.symm y,h,B.apply_symm_apply _⟩, by
      rintro ⟨x,hx,rfl⟩
      simpa using hx⟩
  rw [eq]
  exact lipschitz_null D μ hf hs

end QINilpotent.PaperII
