module

public import QINilpotent.PaperII.Admissible.Differential

/-! Coordinate formula for a horizontal test against a local field.
The indicator lets us keep the same compact set along an approximation. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}

omit [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem component (h : LocalField μ Y) (j) :
    LocalField μ (fun x => (finBasis ℝ V).coord j (Y x)) :=
  h.postcomp ((finBasis ℝ V).coord j).continuous_of_finiteDimensional

omit [SecondCountableTopology G] in
theorem pairing (H : Stratified e D i c) (h : LocalField μ Y) (hf : LocallyLipschitz f)
    (hs : IsCompact s) (t : tsupport f ⊆ s) :
    Integrable (fun x => diff e i f x (Y x)) μ ∧
    (∫ x, diff e i f x (Y x) ∂μ) =
      ∑ j, ∫ x, s.indicator (fun z => (finBasis ℝ V).coord j (Y z)) x *
        Stratified.slope e (i (finBasis ℝ V j)) f x ∂μ := by
  let b := finBasis ℝ V
  let a (j) (x : G) := b.coord j (Y x)
  let r (j) (x : G) := s.indicator (a j) x * Stratified.slope e (i (b j)) f x
  have int (j) : Integrable (r j) μ := by
    have u := ((component h j).pair (slope_field H μ hf (b j))).postcomp
      (P := fun z => z.1*z.2) (by fun_prop)
    have w := (u.integrable.integrableOn_isCompact hs).integrable_indicator hs.measurableSet
    refine w.congr (ae_of_all _ fun x => ?_)
    exact (Set.indicator_mul_left s (a j) (Stratified.slope e (i (b j)) f))
  have eq : (fun x => diff e i f x (Y x)) = fun x => ∑ j, r j x := by
    funext x
    by_cases m : x ∈ s
    · conv_lhs => rw [← b.sum_repr (Y x),_root_.map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      simp only [r,indicator_of_mem m,b,a,diff_basis,Basis.coord_apply,smul_eq_mul]
    rw [diff_out e i (fun q => m (t q)),LinearMap.zero_apply]
    simp [r,indicator_of_notMem m]
  rw [eq]
  exact ⟨integrable_finsetSum _ (fun j _ => int j),integral_finsetSum _ (fun j _ => int j)⟩

end QINilpotent.PaperII.Admissible
