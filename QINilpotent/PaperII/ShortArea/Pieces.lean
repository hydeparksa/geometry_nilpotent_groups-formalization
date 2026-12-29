module

public import QINilpotent.PaperII.ShortSigned.Constant
public import QINilpotent.PaperII.Area.Formula

/-! The patch decomposition only needs nonsingularity on the set being decomposed. We refine the pieces so an arbitrary Borel multiplier is bounded on each one. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s W U : Set G} {a : ℝ}
    {K₀ : Set G} {r b : G → ℝ}

structure Pieces (μ : Measure G) (F : G → G) (r : G → ℝ) (s : Set G) (b : G → ℝ) where
  parts : Set (Set G)
  countable : parts.Countable
  disjoint : parts.Pairwise Disjoint
  patch : ∀ i : parts, Patch μ F r i.val
  subset : ∀ i : parts, i.val ⊆ s
  bounded : ∀ i : parts, ∃ M, ∀ x ∈ i.val, ‖b x‖ ≤ M
  regular : ∀ i : parts, ∀ x ∈ i.val, r x ≠ 0
  cover : ∀ᵐ x ∂μ, x ∈ s → ∃ i : parts, x ∈ i.val

include H in
theorem pieces (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0) (m : MeasurableSet s) (v : Measurable b) :
    Nonempty (Pieces μ F (signed e D F) s b) := by
  let P (C : Set G) := Nonempty (Patch μ F (signed e D F) C) ∧
    (∃ M, ∀ x ∈ C, ‖b x‖ ≤ M) ∧ ∀ x ∈ C, signed e D F x ≠ 0
  suffices h : ∀ A ⊆ s, MeasurableSet A → 0 < μ A →
      ∃ C ⊆ A, IsCompact C ∧ 0 < μ C ∧ P C by
    obtain ⟨I,ci,di,p,y⟩ := packing m h
    refine ⟨⟨I,ci,di,fun i => Classical.choice (p _ i.property).2.2.1,
      fun i => (p _ i.property).1,fun i => (p _ i.property).2.2.2.1,
      fun i => (p _ i.property).2.2.2.2,?_⟩⟩
    filter_upwards [y] with x hx hx'
    obtain ⟨K,t,r⟩ := hx hx'
    exact ⟨⟨K,t⟩,r⟩
  intro A h a n
  obtain ⟨N,C,u,k,c,q⟩ := Crossing.select (p := fun n : ℕ => fun x => ‖b x‖ ≤ n) n
    (Eventually.of_forall fun x _ => exists_nat_ge _)
    (fun _ => a.inter (measurableSet_le v.norm measurable_const))
  obtain ⟨D',f,t,p,z⟩ := keep (p := fun x => pansuAt D F x ∧ signed e D F x ≠ 0) k.measurableSet c
    (((H.ae_pansu μ l).and j).mono fun _ d hx => ⟨d.1,d.2 (h (u hx))⟩)
  obtain ⟨U,W,w,S,b',y,r,fit⟩ := one_window e l t.measurableSet p z
  have count (x) (hx : x ∈ S) := LocalDegree.centred H (μ := μ) l w (fit x hx)
    (z _ (b' hx)).1 (z _ (b' hx)).2
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero r.ne'
  refine ⟨S,b'.trans (f.trans u),y,r,⟨⟨U,W,_,w,y,fit,count x hx,fun v hv => ?_⟩⟩,
    ⟨N,fun _ hv => q _ (f (b' hv))⟩,fun _ hv => (z _ (b' hv)).2⟩
  have op := w.source.measurableSet
  have n' := w.target.mem_nhds (fit x hx).target
  exact ((count v hv).stable op n').unique ((count x hx).stable op n')

end QINilpotent.PaperII.Short
