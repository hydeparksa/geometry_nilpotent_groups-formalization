module

public import QINilpotent.PaperII.Horizon.Common

/-! One limiting horizontal map suffices. It has a nonzero
top minor and inherits every constant vanishing relation on
the minors of any translate. -/
@[expose] public section
namespace QINilpotent.PaperII.Horizon
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {f g : E → G} {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {P : Horizontal e D V} {d : ℕ} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsAddHaarMeasure ν]
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}

structure Common (ν : Measure E) (H : Stratified e D i c) (B : G ≃ G)
    (T : E →L[ℝ] V) (u : E → V) : Prop where
  rank : WeakMinor.null ν u (finrank ℝ E) ≠ ⊤
  transfer : ∀ x d, WeakMinor.null ν (first H B T x) d ≤ WeakMinor.null ν u d

theorem conclusion (H : Stratified e D i c) (ν : Measure E) [IsAddHaarMeasure ν]
    (a : LipschitzWith k B) (b : LipschitzWith l B.symm) (p : Flat e i T)
    (j : Function.Injective T) : ∃ u, Common ν H B T u := by
  obtain ⟨_,m⟩ := p.lip H 1
  obtain ⟨_,r⟩ := EntirePlane.inverse H b j 1
  obtain ⟨g,w⟩ := exists_limit D (a.comp m)
  refine ⟨H.horizontal.p ∘ g,⟨?_,?_⟩⟩
  · exact WeakMinor.rank (Leaf.coordinates H (w.lipschitz (a.comp m)) (w.lower r)) rfl
  intro x d
  obtain ⟨_,h⟩ := p.lip H x
  exact transfer H.horizontal (a.comp h) (common H a w x)

end QINilpotent.PaperII.Horizon
