module

public import QINilpotent.PaperII.LocalDegree.Cutoff
public import QINilpotent.PaperII.Energy.Class
public import QINilpotent.PaperII.Jumps.Divergence

/-! The Jacobian of a based rescaling of a locally Lipschitz map
is the original Jacobian at the corresponding point. Both dilations
have the same scale. -/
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

include H in
omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem rescale_tangent (p : 0 < r) (y : G)
    (h : limitAt D F (x * D.δ r y) A) :
    limitAt D (PaperII.rescale D F x r) y A := by
  intro u
  have t : Tendsto (fun s : ℝ => r*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have a : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [id_eq,mul_zero] using a.const_mul r
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos p hs
  apply ((h u).comp t).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have q : 0 < s := hs
  apply (D.δ (r*s)).injective
  simp only [Function.comp_apply,PaperII.rescale,MulEquiv.apply_symm_apply]
  rw [← H.generates.multiply p q]
  simp [map_mul,← H.generates.multiply p q,mul_assoc]

include H in
theorem rescale_jacobian (l : LocallyLipschitz F) (x : G) (p : 0 < r) :
    ∀ᵐ y ∂μ, signed e D (PaperII.rescale D F x r) y = signed e D F (x * D.δ r y) := by
  have a := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae (H.ae_pansu μ l)
  filter_upwards [(Energy.quasi_delta D μ p).ae a] with y h
  obtain ⟨A,z,c⟩ := h
  rw [signed,signed,(rescale_tangent H p y z).pansu_eq c,z.pansu_eq c]

include H in
omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [FiniteDimensional ℝ V] in
theorem rescale_lipschitz (l : LocallyLipschitz F) (x : G) (p : 0 < r) :
    LocallyLipschitz (PaperII.rescale D F x r) := by
  unfold PaperII.rescale
  simp only [H.generates.symm p]
  exact (delta_lip D (inv_pos.mpr p)).comp
    ((isometry_mul_left _).lipschitzWith.locallyLipschitz.comp
      (l.comp ((isometry_mul_left _).lipschitzWith.locallyLipschitz.comp (delta_lip D p))))

end QINilpotent.PaperII.LocalDegree
