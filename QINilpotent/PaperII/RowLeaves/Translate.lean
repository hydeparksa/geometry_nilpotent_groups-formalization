module

public import QINilpotent.PaperII.RowLeaves.Retraction
public import QINilpotent.PaperII.Relation.Cancellation

/-! A restriction to a left coset is still bilipschitz. Its first
differential is the restriction of the ambient block at every
point where the latter exists. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}

def translated (E : Submodule ℝ V) (f : G → G) (g : G) (z : H.horizontal.H E) :=
  f (g * z.val)

omit [FiniteDimensional ℝ V] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem bounds (E : Submodule ℝ V) (g : G) (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) :
    LipschitzWith k (translated (H := H) E B g) ∧ AntilipschitzWith l (translated (H := H) E B g) := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_mul_left] using! hf.dist_le_mul (g * x.val) (g * y.val)
  · apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simpa only [Equiv.symm_apply_apply,dist_mul_left] using!
      hi.dist_le_mul (B (g * x.val)) (B (g * y.val))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem image_plane (hf : LipschitzWith k f) (b : blockAt H.horizontal f (g * z.val) a) :
    plane (H.leaf E) H (translated (H := H) E f g) z = E.map a := by
  have p : pansuAt D f (g * z.val) := by
    obtain ⟨A,u,_⟩ := b
    exact ⟨A,u,u.continuous hf.locallyLipschitz⟩
  have w : diff (H.leafChart E) (leafIncl e i E)
      (H.horizontal.p ∘ translated (H := H) E f g) z = a.comp E.subtype := by
    apply diff_at
    intro v
    have q := H.block_deriv p v.val
    rw [← (Relation.compatible hf.locallyLipschitz b).1]
    change HasDerivAt (fun s : ℝ => H.horizontal.p (f (g * (z.val * e.exp (s • i v.val))))) _ 0
    simp only [← mul_assoc]
    exact q
  rw [plane,w,LinearMap.range_comp,Submodule.range_subtype]

end QINilpotent.PaperII.RowLeaves
