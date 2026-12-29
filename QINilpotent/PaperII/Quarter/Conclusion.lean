module

public import QINilpotent.PaperII.Quarter.Planes

/-! Paper II, Theorem mult:multiple. Transport one pair by
the full group. Every horizontal block multiplies its transport
by another element of the same group, so the dichotomy gives
the hypothesis of mult:complex in a spanning set of directions. -/
@[expose] public section
namespace QINilpotent.PaperII.Quarter
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct
open EntirePlane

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
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {a : V ≃ₗ[ℝ] V} {k l : ℝ≥0}
open Graph

theorem affinity (r : Reduced H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (d : finrank ℝ (hSpace T μ) = 2) : globalAffinity D := by
  obtain ⟨Q,q⟩ := turn d
  obtain ⟨J,j,w⟩ := extend p q
  obtain ⟨x,h,n⟩ := mem_weights.mp p.highest.occurs
  let v : hSpace T μ := ⟨x,h⟩
  let y := (Q v).val
  have b : LinearIndependent ℝ ![x,y] := by
    have m : J x = y := w v
    rw [← m]
    exact independent j.square n
  have a : e.ad (i x) (i y) = 0 := plane_commutes H d
    (HighestSpace.commuting r p u s d.ge) h (Q v).property
  intro F k l hf hi
  apply mult_complex (μ := vol) H hf hi (spanning r.simple n)
  rintro _ ⟨g,m,rfl⟩
  let A := operator g
  let P := A.comp (HighestSpace.plane x y)
  have f : Flat e i P := fun z t => Graph.commute_image (mem_operators.mpr m)
    (HighestSpace.flat H a z t)
  refine ⟨P,J,by unfold P; rw [ContinuousLinearMap.comp_apply,HighestSpace.plane_one]; rfl,
    g.injective.comp (injective b),f,j.square,?_⟩
  filter_upwards [Energy.full_blocks H vol hf hi] with z t
  obtain ⟨c,e,m'⟩ := t
  refine ⟨c.toLinearMap,m',?_,?_⟩
  · simp only [P,ContinuousLinearMap.comp_apply,HighestSpace.plane_one]
    exact (map_ne_zero_iff c c.injective).mpr ((map_ne_zero_iff g g.injective).mpr n)
  simp only [P,ContinuousLinearMap.comp_apply,HighestSpace.plane_one,HighestSpace.plane_I]
  exact dichotomy p q j ((fullGroup H.horizontal).mul_mem e m) v (fun z => n (congrArg Subtype.val z))

theorem mult_multiple (r : Reduced H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T)) :
    finrank ℝ (hSpace T μ) = 1 := by
  have h := HighestSpace.at_most_two r p u s
  have : Nontrivial (hSpace T μ) := Submodule.nontrivial_iff_ne_bot.mpr p.highest.occurs
  have k : 0 < finrank ℝ (hSpace T μ) := Module.finrank_pos
  by_contra v
  exact CompactCase.failure r.normal (affinity r p u s (by omega))

end QINilpotent.PaperII.Quarter
