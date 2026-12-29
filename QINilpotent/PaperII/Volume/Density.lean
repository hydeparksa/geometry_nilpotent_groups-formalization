module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import QINilpotent.PaperII.Shared.Haar

/-! The density in red:closed. We choose a Borel representative of
the Radon–Nikodym derivative, bounded on both sides at every point.
The same representative works for all the test forms. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G : Type*} [MeasurableSpace G] (μ : Measure G)

structure HaarDensity (F : G → G) (w : G → ℝ) : Prop where
  measurable : Measurable w
  bounds : ∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ w x ∧ w x ≤ b
  map_eq : μ.map F = μ.withDensity (fun x => ENNReal.ofReal (w x))

variable {μ} {F : G → G} {w : G → ℝ}

theorem HaarDensity.pos (hw : HaarDensity μ F w) (x : G) : 0 < w x := by
  obtain ⟨_,_,ha,h⟩ := hw.bounds
  exact ha.trans_le (h x).1

theorem HaarDensity.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : HaarDensity μ F w) (hm : MeasurableEmbedding F) (f : G → E) :
    (∫ x, w x • f x ∂μ) = ∫ y, f (F y) ∂μ := by
  rw [← hm.integral_map,hw.map_eq,integral_withDensity_eq_integral_toReal_smul
    hw.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hw.pos _).le]

theorem density_of_bounds [SigmaFinite μ] (hm : MeasurableEmbedding F)
    {a b : ℝ≥0} (ha : 0 < a)
    (bounds : ∀ s, MeasurableSet s → (a : ENNReal) * μ s ≤ (μ.map F) s ∧
      (μ.map F) s ≤ (b : ENNReal) * μ s) : ∃ w, HaarDensity μ F w := by
  have := hm.sigmaFinite_map (μ := μ)
  have ac : μ.map F ≪ μ := by
    refine AbsolutelyContinuous.mk fun s hs h => nonpos_iff_eq_zero.mp ?_
    simpa only [h,mul_zero] using (bounds s hs).2
  let d := (μ.map F).rnDeriv μ
  have md : Measurable d := measurable_rnDeriv _ _
  have eq : μ.withDensity d = μ.map F := withDensity_rnDeriv_eq _ _ ac
  have lo : (fun _ => (a : ENNReal)) ≤ᵐ[μ] d := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
    rw [setLIntegral_const,← withDensity_apply _ hs,eq]
    exact (bounds s hs).1
  have hi : d ≤ᵐ[μ] fun _ => (b : ENNReal) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite md fun s hs _ => ?_
    rw [setLIntegral_const,← withDensity_apply _ hs,eq]
    exact (bounds s hs).2
  let w (x : G) := max (a : ℝ) (min (b : ℝ) (d x).toReal)
  refine ⟨w,measurable_const.max (measurable_const.min md.ennreal_toReal),
    ⟨a,max (a : ℝ) b,NNReal.coe_pos.mpr ha,fun x =>
      ⟨le_max_left _ _,max_le_max le_rfl (min_le_left _ _)⟩⟩,eq.symm.trans ?_⟩
  apply withDensity_congr_ae
  filter_upwards [lo,hi] with x hx hy
  have hn := ne_top_of_le_ne_top ENNReal.coe_ne_top hy
  have lower : (a : ℝ) ≤ (d x).toReal := ENNReal.toReal_mono hn hx
  have upper : (d x).toReal ≤ b := ENNReal.toReal_mono ENNReal.coe_ne_top hy
  rw [show w x = (d x).toReal by simp only [w,min_eq_right upper,max_eq_right lower],
    ENNReal.ofReal_toReal hn]

variable [MetricSpace G] [BorelSpace G]
    {B : G ≃ G} {K J : ℝ≥0}

theorem bilip_embedding (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    MeasurableEmbedding B :=
  (show G ≃ᵐ G from ⟨B,hf.continuous.measurable,hi.continuous.measurable⟩).measurableEmbedding

variable [Group G] (D : Dilations G)
    [IsIsometricSMul G G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] (μ : Measure G) [IsHaarMeasure μ]

include D in
theorem bilip_density (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    ∃ w, HaarDensity μ B w := by
  obtain ⟨a,ha,u⟩ := lipschitz_volume D μ K
  obtain ⟨b,_,v⟩ := lipschitz_volume D μ J
  apply density_of_bounds (bilip_embedding hf hi) (b := b) (inv_pos.mpr ha)
  intro s hs
  rw [Measure.map_apply hf.continuous.measurable hs]
  constructor
  · rw [ENNReal.coe_inv ha.ne',mul_comm,← div_eq_mul_inv,
      ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top,mul_comm]
    simpa only [Set.image_preimage_eq _ B.surjective] using
      u (hf.lipschitzOnWith (s := B ⁻¹' s))
  · rw [← B.image_symm_eq_preimage]
    exact v hi.lipschitzOnWith

end QINilpotent.PaperII
