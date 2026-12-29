module

public import QINilpotent.PaperII.Energy.Criterion

/-! Left translation in the source or target preserves the class of
maps. We allow both translations here to accommodate the normalisations. -/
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

def moved (B : G ≃ G) (a b : G) := (Equiv.mulLeft b).trans (B.trans (Equiv.mulLeft a))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem moved_lip (hf : LipschitzWith K B) (a b : G) :
    LipschitzWith K (moved B a b) := by
  simpa only [one_mul,mul_one] using!
    (isometry_mul_left a).lipschitzWith.comp (hf.comp (isometry_mul_left b).lipschitzWith)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [FiniteDimensional ℝ V] [IsTopologicalGroup G] [IsIsometricSMul G G] in
theorem moved_limit {x : G} {A : G → G} (a b : G) :
    limitAt D (moved B a b) x A ↔ limitAt D B (b*x) A := by
  have eq (r : ℝ) (u : G) : rescale D (moved B a b) x r u = rescale D B (b*x) r u := by
    change (D.δ r).symm ((a * B (b*x))⁻¹ * (a * B (b * (x * D.δ r u)))) = _
    rw [rescale,mul_inv_rev,mul_assoc,inv_mul_cancel_left,mul_assoc b]
  simp only [limitAt,eq]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem moved_pansu (e : ExpChart G L) (D : Dilations G) (B : G ≃ G) (a b x : G) :
    pansu e D (moved B a b) x = pansu e D B (b*x) := by
  by_cases h : pansuAt D B (b*x)
  · obtain ⟨A,h,c⟩ := h
    rw [((moved_limit a b).mpr h).pansu_eq c,h.pansu_eq c]
  have hh : ¬ pansuAt D (moved B a b) x := by
    rintro ⟨A,ha,c⟩
    exact h ⟨A,(moved_limit a b).mp ha,c⟩
  rw [pansu_zero e h,pansu_zero e hh]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ L] in
theorem moved_gradient (B : G ≃ G) (a b x : G) :
    gradient H (moved B a b) x = gradient H B (b*x) := by
  rw [gradient,gradient,Stratified.pansuBlock,Stratified.pansuBlock,moved_pansu]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem moved_offset (B : G ≃ G) (a b x : G) :
    H.offset (moved B a b) x = H.offset B (b*x) + H.horizontal.p a + H.horizontal.p b := by
  change H.horizontal.p (a*B (b*x)) - H.horizontal.p x = _
  rw [Stratified.offset,H.horizontal.add,H.horizontal.add]
  abel

variable {H μ}

theorem Admissible.move (h : Admissible μ H.horizontal M K J B) (a b : G) :
    Admissible μ H.horizontal M K J (moved B a b) := by
  have lip := moved_lip h.lip a b
  have inv : LipschitzWith J (moved B a b).symm := moved_lip h.inv b⁻¹ a⁻¹
  have m := (measurePreserving_mul_left μ b).quasiMeasurePreserving
  refine ⟨lip,inv,?_,?_⟩
  · obtain ⟨x,hx⟩ := (m.ae (H.ae_pansu μ h.lip.locallyLipschitz)).exists
    have pos := (orientation_at H μ h.lip h.inv hx).mp h.degree
    obtain ⟨A,hx,c⟩ := hx
    apply (orientation_at H μ lip inv (x := x) ⟨A,(moved_limit a b).mpr hx,c⟩).mpr
    rwa [Stratified.signed,moved_pansu]
  · filter_upwards [m.ae h.blocks] with x hx
    obtain ⟨p,hp,A,d,gr,hb⟩ := hx
    exact ⟨p,hp,A,(moved_limit a b).mpr d,gr,hb⟩

end QINilpotent.PaperII.Energy
