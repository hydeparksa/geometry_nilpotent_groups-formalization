module

public import QINilpotent.PaperII.OrbitForms.Uniqueness

/-! Pass to the commuting translates. The full derivative and the
approximation of the inverse coordinates are both available there. -/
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

def Cover (J : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (P : ι → Submodule ℝ V) : Prop :=
  ∀ A ∈ operators J, ∃ i, push A R ∈ orbit J (P i)

def Good (ν : Measure E) (J : Subgroup (V ≃ₗ[ℝ] V)) (T : E →L[ℝ] V) (u : E → V) : Prop :=
  ∀ᵐ z ∂ν, ∃ a ∈ J, fderiv ℝ u z = (operator a).comp T

theorem good_leaves (H : Stratified e D i c) (vol : Measure G) [IsHaarMeasure vol]
    (ν : Measure E) [IsAddHaarMeasure ν] (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (p : Flat e i T) : ∀ᵐ x ∂vol, Good ν (fullGroup H.horizontal) T (first H B T x) := by
  obtain ⟨_,r⟩ := uniform H hf p
  filter_upwards [sheet_ae (e := e) (i := i) (T := T) (ν := ν) (Energy.full_blocks H vol hf hi)]
    with x h
  filter_upwards [h,(r x).ae_differentiableAt] with z t u
  obtain ⟨a,m,v⟩ := t
  exact ⟨a,m,ContinuousLinearMap.ext (p.block (J := ContinuousLinearMap.id ℝ V) hf v u)⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem approximates (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (p : Flat e i T) (j : Function.Injective T) (x : G) :
    ApproximatesCoordinates ν (first H B T x) := by
  obtain ⟨_,r⟩ := p.lip H x
  obtain ⟨_,s⟩ := EntirePlane.inverse H hi j x
  exact Leaf.coordinates H (hf.comp r) s

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem carries_of_mem (r : ∀ z, T z ∈ R) (h : push (operator a) R ∈ orbit J S) :
    Carries J S ((operator a).comp T) := by
  obtain ⟨A,b,t⟩ := h
  refine ⟨A,b,fun z => ?_⟩
  dsimp only at t
  rw [t]
  exact ⟨T z,r z,rfl⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure ν] in
theorem Good.frame (h : Good ν J T u) (j : Function.Injective T) (r : ∀ z, T z ∈ R)
    (c : Cover J R P) : ∀ᵐ z ∂ν, Frame J P (fderiv ℝ u z) := by
  filter_upwards [h] with z t
  obtain ⟨a,m,q⟩ := t
  obtain ⟨i,e⟩ := c (operator a) (mem_operators.mpr m)
  rw [q]
  exact ⟨a.injective.comp j,i,carries_of_mem r e⟩

end QINilpotent.PaperII.OrbitForms
