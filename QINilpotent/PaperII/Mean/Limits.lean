module

public import QINilpotent.PaperII.Mean.Normalised

/-! Locally uniform bounds on the two normalised derivatives, and
their limits at every point with a homomorphic blow-up. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier
open Profile

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem normal_bound (hf : LocallyLipschitz F) {S : Set G} (hs : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖φ.normalSpace H F r x‖ ≤ B ∧ ‖φ.normalTime H F r x‖ ≤ B := by
  obtain ⟨R,_,bd⟩ := φ.jet_bound H (IsJet.next IsJet.base) hf
    (isCompact_singleton (x := (0 : ℝ × L))) hs
  have sm : Continuous (fun j : Tangent (ℝ × L) L => (spacePart e j,timePart e j)) :=
    (smooth_spacePart H).continuous.prodMk (smooth_timePart H).continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Tangent (ℝ × L) L) R).exists_bound_of_continuousOn
    sm.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx r hr le => ?_⟩
  let j := prolong (φ.centred H (PaperII.rescale D F x r)) 0
  have b := hB j (mem_closedBall.mpr (by rw [dist_zero_right]; exact bd x hx r hr le _ rfl))
  have cf := continuous_rescale D hf.continuous x hr
  rw [normalSpace,normalTime,φ.origin_space H cf,φ.origin_time H cf]
  rw [Prod.norm_def] at b
  exact max_le_iff.mp (b.trans (le_max_right _ _))

theorem normal_limit (hf : LocallyLipschitz F) {x : G} {A : G →* G} (lim : limitAt D F x A)
    (ha : Continuous A) :
    Tendsto (fun r => φ.normalSpace H F r x) (𝓝[>] 0) (𝓝 (e.logHom e A ha)) ∧
    Tendsto (fun r => φ.normalTime H F r x) (𝓝[>] 0) (𝓝 0) := by
  have j := φ.jet_limit H (IsJet.next IsJet.base) hf lim 0
  have u := ((smooth_spacePart H).continuous.tendsto _).comp j
  have v := ((smooth_timePart H).continuous.tendsto _).comp j
  simp only [Function.comp_def,id,← φ.origin_space H ha,← φ.origin_time H ha,
    (φ.origin_hom H A ha).1,(φ.origin_hom H A ha).2] at u v
  constructor
  · refine u.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (φ.origin_space H (continuous_rescale D hf.continuous x hr)).symm
  · refine v.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (φ.origin_time H (continuous_rescale D hf.continuous x hr)).symm

end Mollifier
end QINilpotent.PaperII
