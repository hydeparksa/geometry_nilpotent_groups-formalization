module

public import QINilpotent.PaperII.Energy.Localised

/-! The product derivative defines a compactly supported square
integrable field and represents the horizontal distributional derivative. -/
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

open Weak Sobolev

omit [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ]
  [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem field_continuous {E : Type*} [NormedAddCommGroup E] {f : G → E}
    (h : Continuous f) : LocalField μ f :=
  ⟨h.aestronglyMeasurable,fun _ hs => hs.exists_bound_of_continuousOn h.continuousOn⟩

omit [SecondCountableTopology G] [IsTopologicalGroup G] [IsIsometricSMul G G] in
theorem field_square {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : G → E} (h : LocalField μ f) {s : Set G} (hs : IsCompact s) (z : ∀ x ∉ s, f x = 0) :
    MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm h.measurable).mpr
  have g := h.postcomp (P := fun x => ‖x‖^2) (by fun_prop)
  exact (g.integrable.integrableOn_isCompact hs).integrable_of_forall_notMem_eq_zero
    (fun x hx => by simp [z x hx])

theorem local_field (hf : LocallyLipschitz F) (φ : Kernel e) :
    LocalField μ (localGradient H F φ) := by
  let c (x : G) := (cutDifferential i φ x).smulRight (H.offset F x)
  have hc : Continuous c :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ V V).continuous.comp
      (continuous_cut H φ)).clm_apply (H.offset_local hf).continuous
  have f := (field_continuous μ (test_cont φ)).pair (gradient_field H μ hf)
  exact (f.pair (field_continuous μ hc)).postcomp
    (P := fun z => z.1.1 • z.1.2 + z.2) (by fun_prop)

noncomputable def localInput (F : G → G) (φ : Kernel e) (j : ι) (x : G) :=
  v.coord j (φ.val x • H.offset F x)

theorem local_matrix (hf : LocallyLipschitz F) (φ : Kernel e) :
    HasGradient (e := e) (i := i) v μ (localInput H v F φ)
      (fun x => entries v (localGradient H F φ x)) := by
  have li (j) : LocallyLipschitz (localInput H v F φ j) :=
    (v.coord j).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp (local_input H hf φ)
  constructor
  · intro j
    apply field_square μ (field_continuous μ (li j).continuous) (test_compact φ)
    exact fun x hx => by simp [localInput,image_eq_zero_of_notMem_tsupport hx]
  · intro p
    have h := (local_field H μ hf φ).postcomp ((entries v).continuous)
    apply field_square μ (h.postcomp (PiLp.continuous_apply 2 _ p)) (test_compact φ)
    intro x hx
    simp [localGradient_out H hx]
  · intro p ψ
    refine (H.weak_of_lines μ (v p.2) (li p.1)
      (d := fun x => entries v (localGradient H F φ x) p) ?_ ψ).2
    filter_upwards [H.ae_pansu μ hf] with x hx
    exact (v.coord p.1).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (local_deriv H hx φ (v p.2))

end QINilpotent.PaperII.Energy
