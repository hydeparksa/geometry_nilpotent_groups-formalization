module

public import QINilpotent.PaperII.Crossing.Window

/-! Data kept on each compact piece. The function d is a bounded
measurable representative of the crossing speed on its image.
At non-zero speed the pieces will be chosen injective for both
the original map and the mixed map. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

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
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}

structure Sheet (H : Stratified e D i c) (F : G → G) (f : G → ℝ) (v : V) (K : Set G) where
  source : Set G
  target : Set G
  window : Window F source target
  compact : IsCompact K
  fits : ∀ x ∈ K, Fits F source target x
  regular : ∀ x ∈ K, signed e D F x ≠ 0
  trace : ∀ x ∈ K, Trace H.horizontal v F f source x (speed H F f v x)
  d : G → ℝ
  meas : Measurable d
  bound : ∃ M : ℝ, ∀ x ∈ K, ‖d (F x)‖ ≤ M
  agrees : ∀ x ∈ K, d (F x) = speed H F f v x
  orientation : ℝ
  sign_eq : ∀ x ∈ K, sign (speed H F f v x) = orientation
  separates : orientation ≠ 0 → ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ,
    F y = path H.horizontal (F x) v r → f y = f x → r = 0

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [Group G] [IsHaarMeasure μ] in
theorem lift_data (k : IsCompact K) (u : Continuous F)
    (a : ∀ x ∈ K, Fits F U W x) (t : Measurable b) :
    ∃ r : G → ℝ, Measurable r ∧ ∀ x ∈ K, r (F x) = b x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp k
  let l := fun x : K => F x.val
  have i : Function.Injective l := fun x y h =>
    Subtype.ext (unique (a y y.property) (a x x.property).source h)
  have m := ((u.comp (continuous_subtypeVal (p := (· ∈ K)))).isClosedEmbedding i).measurableEmbedding
  obtain ⟨r,j,s⟩ := m.exists_measurable_extend (t.comp measurable_subtypeVal)
    (fun _ => inferInstance)
  exact ⟨r,j,fun x h => congrFun s ⟨x,h⟩⟩

omit [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
  [FiniteDimensional ℝ V] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem refine_injective (c : Coordinate H.horizontal v τ)
    (i : InjOn (mixed H.horizontal v τ F f) K) (x : G) (h : x ∈ K)
    (y : G) (b : y ∈ K) (r : ℝ) (t : F y = path H.horizontal (F x) v r) (s : f y = f x) :
    r = 0 := by
  have a : y = x := i b h (by simp only [mixed,t,s,c.same])
  have w := c.along (F x) r
  rw [← t,a] at w
  linarith

end QINilpotent.PaperII.Crossing
