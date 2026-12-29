module

public import QINilpotent.PaperII.LocalDegree.Plateau

/-! At a regular point the tangent is a graded automorphism.
Stability of the cut-off integral computes its value at every
sufficiently small scale. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalDegree
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Degree Crossing

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ}
    {A : G →* G} {χ η : Kernel e}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem bijective (m : limitAt D F x A) (b : Continuous A) (j : signed e D F x ≠ 0) :
    Function.Bijective A := by
  obtain ⟨B,h,u⟩ := undo m b j
  refine ⟨Function.LeftInverse.injective (show Function.LeftInverse B A from u),fun y => ?_⟩
  let T := (pansu e D F x).toLinearMap.equivOfDetNeZero j
  obtain ⟨z,t⟩ := T.surjective (e.exp.symm y)
  change pansu e D F x z = _ at t
  exact ⟨e.exp z,by rw [← e.exp_logHom e A b,← m.pansu_eq b,t,e.exp.apply_symm_apply]⟩

include H in
theorem at_tangent (l : LocallyLipschitz F) (m : limitAt D F x A)
    (b : Continuous A) (j : signed e D F x ≠ 0) (p : covers A χ η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫ y, χ.val y * (η.val (PaperII.rescale D F x r y) *
        signed e D (PaperII.rescale D F x r) y) ∂μ) =
      sign (signed e D F x) * ∫ z, η.val z ∂μ := by
  obtain ⟨_,lip⟩ := m.tangent.exists_lip l
  have t := degree_linear H μ lip (bijective m b j) η
  rw [← m.pansu_eq lip.continuous] at t
  let P (r : ℝ) := PaperII.rescale D F x r
  let L := 𝓝[>] (0:ℝ)
  have lim (y : G) : Tendsto (Function.uncurry P) (L ×ˢ 𝓝 y) (𝓝 (A y)) :=
    rescale_variable_local l tendsto_fst ((m y).comp tendsto_fst) tendsto_snd
  obtain ⟨ε,pos,h⟩ := close H μ lip.locallyLipschitz p
  have d := (tendstoLocallyUniformly_iff_forall_isCompact.mp (chart_limit e b lim)) _
    ((value_compact χ).fderiv ℝ).isCompact
  filter_upwards [self_mem_nhdsWithin,Metric.tendstoUniformlyOn_iff.mp d ε pos] with r hr q
  exact (h _ (rescale_lipschitz H l x hr) (fun y hy => by rw [dist_comm]; exact q y hy)).trans t

end QINilpotent.PaperII.LocalDegree
