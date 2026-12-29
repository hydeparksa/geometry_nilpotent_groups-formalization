module

public import QINilpotent.PaperII.Energy.Absorption
public import QINilpotent.PaperII.Energy.Rebase

/-! Pass from an arbitrarily small error on a fixed enlarged ball to
red:caccioppoli. Target translations ensure the same comparison
constant on every translated ball. -/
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
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}

def Enlarged (M : Subgroup (V ≃ₗ[ℝ] V)) (K J : ℝ≥0) :=
  ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : G ≃ G, Admissible μ H.horizontal M K J B →
      energy H μ B (1/2) ≤ ε * energy H μ B R + C * oscillation H μ B 0 R

noncomputable def localMap (B : G ≃ G) (r : ℝ) (b : V) (y : G) :=
  zoom D (moved B (H.horizontal.lift (-b - H.horizontal.p y)) y) r

omit [SecondCountableTopology G] [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G]
  [BorelSpace G] in
theorem local_energy (B : G ≃ G) (hr : 0 < r) (b : V) (y : G) (R : ℝ) :
    energy H μ (localMap H B r b y) R =
      sample D μ (fun x => ‖gradient H B x‖^2) r R y := by
  simp only [energy,localMap,gradient_zoom H _ hr,moved_gradient,sample]

omit [SecondCountableTopology G] [IsHaarMeasure μ] [IsIsometricSMul G G] [LocallyCompactSpace G]
  [BorelSpace G] [FiniteDimensional ℝ V] in
theorem local_oscillation (B : G ≃ G) (hr : 0 < r) (b : V) (y : G) (R : ℝ) :
    oscillation H μ (localMap H B r b y) 0 R =
      (r⁻¹)^2 * sample D μ (fun x => ‖H.offset B x - b‖^2) r R y := by
  rw [oscillation,sample,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_zero,localMap,zoom_offset H _ hr,moved_offset,Horizontal.lift,H.horizontal.proj,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),mul_pow]
  congr 3
  abel

theorem caccioppoli_of_enlarged (h : Enlarged H μ M K J) : Caccioppoli H μ M K J := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := Weak.haar_right e D μ H.smooth
  obtain ⟨R,hR,large⟩ := h
  have hp := volume_pos D μ (by norm_num : (0 : ℝ) < 1/2)
  have hq := volume_pos D μ (zero_lt_one.trans_le hR)
  obtain ⟨C,hC,step⟩ := large (μ.real (ball (1 : G) (1/2)) /
    (8 * μ.real (ball (1 : G) R))) (by positivity)
  refine ⟨8 * (C * (2*R)^2 * μ.real (ball (1 : G) R) / μ.real (ball (1 : G) (1/2))),
    by positivity,fun B hB b => ?_⟩
  have f := (gradient_field H μ hB.lip.locallyLipschitz).postcomp
    (P := fun v : V →L[ℝ] V => ‖v‖^2) (by fun_prop)
  have cu := (H.offset_local hB.lip.locallyLipschitz).continuous
  have cg : Continuous (fun x => ‖H.offset B x - b‖^2) := (cu.sub continuous_const).norm.pow _
  have g : LocalField μ (fun x => ‖H.offset B x - b‖^2) :=
    ⟨cg.aestronglyMeasurable,fun _ hs => hs.exists_bound_of_continuousOn cg.continuousOn⟩
  apply absorb D μ hR hC f (fun _ => sq_nonneg _) g (fun _ => sq_nonneg _)
  intro r hr y
  have hm : Admissible μ H.horizontal M K J (localMap H B r b y) :=
    (hB.move _ _).dilate hr
  have z := step _ hm
  rw [local_energy H μ B hr,local_energy H μ B hr,local_oscillation H μ B hr,← mul_assoc C] at z
  exact z

end QINilpotent.PaperII.Energy
