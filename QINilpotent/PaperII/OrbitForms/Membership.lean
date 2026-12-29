module

public import QINilpotent.PaperII.OrbitForms.Global

/-! Lemma mult:membership. The larger plane has one orbit label at
every attained invertible horizontal block. Only the smaller plane
parametrised by T is assumed to commute. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit
open Horizon

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {f g : E → G} {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {J : Subgroup (V ≃ₗ[ℝ] V)} {d : ℕ} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsAddHaarMeasure ν]
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}
variable {A : V →ₗ[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {ι : Type*} {P : ι → Submodule ℝ V}
    {R S : Submodule ℝ V} {u : E → V} {a : V ≃ₗ[ℝ] V}

omit [MeasurableSpace E] [BorelSpace E] in
theorem mult_membership [Countable ι] (vol : Measure G) [IsHaarMeasure vol]
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (p : Flat e i T) (j : Function.Injective T) (n : 2 ≤ finrank ℝ E)
    (r : ∀ z, T z ∈ R) (q : PolarGroup (fullGroup H.horizontal))
    (s : Separated (finrank ℝ E) (fullGroup H.horizontal) P) (c : Cover (fullGroup H.horizontal) R P) :
    ∃ b, ∀ a ∈ fullGroup H.horizontal, ∀ x, blockAt H.horizontal B x a.toLinearMap →
      push (operator a) R ∈ orbit (fullGroup H.horizontal) (P b) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let ν : Measure E := Measure.addHaar
  obtain ⟨b,h⟩ := global vol ν hf hi p j n r q s c
  refine ⟨b,fun a m x t => ?_⟩
  obtain ⟨y,e⟩ := c (operator a) (mem_operators.mpr m)
  have v := carries_of_mem r e
  have w := supported_at_block (d := finrank ℝ E) hf p t h
  have z : b = y := supported_unique q s
    (linear_rank (L := (operator a).comp T) ν (a.injective.comp j)) le_rfl w (by
      filter_upwards with z
      rw [ContinuousLinearMap.fderiv]
      exact v)
  exact z.symm ▸ e

omit [MeasurableSpace E] [BorelSpace E] in
theorem membership_ae [Countable ι] (vol : Measure G) [IsHaarMeasure vol]
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (p : Flat e i T) (j : Function.Injective T) (n : 2 ≤ finrank ℝ E)
    (r : ∀ z, T z ∈ R) (q : PolarGroup (fullGroup H.horizontal))
    (s : Separated (finrank ℝ E) (fullGroup H.horizontal) P) (c : Cover (fullGroup H.horizontal) R P) :
    ∃ b, ∀ᵐ x ∂vol, ∃ a ∈ fullGroup H.horizontal, blockAt H.horizontal B x a.toLinearMap ∧
      push (operator a) R ∈ orbit (fullGroup H.horizontal) (P b) := by
  obtain ⟨b,h⟩ := mult_membership vol hf hi p j n r q s c
  refine ⟨b,?_⟩
  filter_upwards [Energy.full_blocks H vol hf hi] with x u
  obtain ⟨a,m,t⟩ := u
  exact ⟨a,m,t,h a m x t⟩

end QINilpotent.PaperII.OrbitForms
