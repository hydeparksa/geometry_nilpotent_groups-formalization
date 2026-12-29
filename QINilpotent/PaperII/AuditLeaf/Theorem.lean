module

public import QINilpotent.PaperII.AuditLeaf.Planes
public import QINilpotent.PaperII.Rows.Conclusion

/-! Both assertions of mult:leaf, with Grassmannian Borel weights and essentially bounded measurable coefficients. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set MeasureTheory NNReal Forms Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {k l : ℝ≥0}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem leaf_weight {f : E → W} (hf : LipschitzWith k f)
    (rank : ∀ᵐ x ∂μ, finrank ℝ (plane f x) ≤ d)
    {Φ : Plane W d → ℝ} (h : Measurable Φ) (b : ∃ M, ∀ P, ‖Φ P‖ ≤ M)
    (α : Form W d) : weakClosed μ (weighted f (Plane.extend Φ) α) :=
  mult_leaf_one hf rank (Plane.weight h b) α

theorem representative {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a : X → ℝ} (ma : AEMeasurable a ν) (ha : ∃ M, ∀ᵐ x ∂ν, ‖a x‖ ≤ M) :
    ∃ b : X → ℝ, Bounded b ∧ a =ᵐ[ν] b := by
  obtain ⟨M,t⟩ := ha
  let b := ma.mk a
  refine ⟨fun x => min M (max (-M) (b x)),⟨?_,|M|,fun x => ?_⟩,?_⟩
  · exact measurable_const.min (measurable_const.max ma.measurable_mk)
  · rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le M) ((neg_le_neg (le_abs_self M)).trans (le_max_left _ _)),
      (min_le_left _ _).trans (le_abs_self _)⟩
  · filter_upwards [t,ma.ae_eq_mk] with x hx ex
    rw [Real.norm_eq_abs,abs_le] at hx
    rw [show b x = a x from ex.symm,max_eq_right hx.1,min_eq_right hx.2]

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem leaf_constant {f : E → G} {a : E → ℝ} (H : Stratified e D i c)
    (hf : LipschitzWith k f) (hi : AntilipschitzWith l f)
    (hd : d < finrank ℝ E) (ma : AEMeasurable a μ)
    (ha : ∃ M, ∀ᵐ x ∂μ, ‖a x‖ ≤ M)
    (t : ∀ α : Form V d, weakClosed μ (fun x => a x •
      α.compContinuousLinearMap (fderiv ℝ (H.horizontal.p ∘ f) x))) :
    ∃ b : ℝ, ∀ᵐ x ∂μ, a x = b := by
  obtain ⟨u,b,eq⟩ := representative ma ha
  suffices q : ∀ α : Form V d, weakClosed μ (fun x => u x •
      α.compContinuousLinearMap (fderiv ℝ (H.horizontal.p ∘ f) x)) by
    obtain ⟨z,hz⟩ := mult_leaf_two H hf hi hd b q
    exact ⟨z,eq.trans hz⟩
  intro α χ hc hs v
  refine Eq.trans (integral_congr_ae ?_) (t α χ hc hs v)
  filter_upwards [eq] with x hx
  rw [hx]

end QINilpotent.PaperII.Audit
