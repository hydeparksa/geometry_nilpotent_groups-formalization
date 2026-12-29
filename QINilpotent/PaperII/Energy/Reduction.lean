module

public import QINilpotent.PaperII.Energy.Projected

/-! From the projected estimate on a fixed enlarged ball to
red:caccioppoli. Only the projected estimate depends on the
particular linear combination of homology tests. -/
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
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (A : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))

def ProjectedEstimate (M : Subgroup (V ≃ₗ[ℝ] V)) (K J : ℝ≥0) :=
  ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : G ≃ G, Admissible μ H.horizontal M K J B →
      normalEnergy H μ v A B ≤ ε * energy H μ B R + C * oscillation H μ B 0 R

omit [SecondCountableTopology G] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem oscillation_mono (hf : Continuous F) (b : V) :
    Monotone (oscillation H μ F b) := fun _ _ h =>
  integral_mono_measure (restrict_mono (ball_subset_ball h) le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (offset_integrable H μ hf b _)

omit [SecondCountableTopology G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [BorelSpace G] [IsHaarMeasure μ] [LocallyCompactSpace G] in
theorem oscillation_nonneg (F : G → G) (b : V) (r : ℝ) :
    0 ≤ oscillation H μ F b r := integral_nonneg (fun _ => sq_nonneg _)

theorem enlarged_of_projected (ha : Projected.noRankOne A)
    (hp : ProjectedEstimate H μ v A M K J) : Enlarged H μ M K J := by
  obtain ⟨R,hR,large⟩ := hp
  obtain ⟨φ,hφ⟩ := cut_exists (e := e) (D := D) (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨C,hC,lower⟩ := local_projected H μ v A ha
  obtain ⟨B,hB,upper⟩ := local_upper H μ v A hφ
  refine ⟨R,hR,fun ε he => ?_⟩
  let δ := ε / (2*C+1)
  obtain ⟨T,hT,test⟩ := large δ (by unfold δ; positivity)
  have bd : C*2*δ ≤ ε := by
    rw [show C*2*δ = ε * (C*2/(2*C+1)) from by unfold δ; ring]
    exact mul_le_of_le_one_right he.le ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨C*(2*T+B),by positivity,fun U h => ?_⟩
  have hf := h.lip.locallyLipschitz
  refine (lower U hf φ hφ).trans ((mul_le_mul_of_nonneg_left (upper U hf) hC).trans ?_)
  calc
    _ ≤ C * (2 * (δ * energy H μ U R + T * oscillation H μ U 0 R) +
        B * oscillation H μ U 0 R) := by
      gcongr
      · exact test U h
      · exact oscillation_mono H μ hf.continuous _ hR
    _ = C*2*δ*energy H μ U R + C*(2*T+B)*oscillation H μ U 0 R := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right bd (energy_nonneg H μ U R)) _

theorem caccioppoli_of_projected (ha : Projected.noRankOne A)
    (hp : ProjectedEstimate H μ v A M K J) : Caccioppoli H μ M K J :=
  caccioppoli_of_enlarged H μ (enlarged_of_projected H μ v A ha hp)

end QINilpotent.PaperII.Energy
