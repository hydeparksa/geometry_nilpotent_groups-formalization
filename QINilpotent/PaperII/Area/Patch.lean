module

public import QINilpotent.PaperII.LocalDegree.Sign

/-! Decompose a measurable source set into compact patches.
On a patch the signed Jacobian has constant sign, equal to
the density on its entire window. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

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
    {K A : Set G} {r : G → ℝ} {M : ℝ}

structure Patch (μ : Measure G) (F : G → G) (r : G → ℝ) (K : Set G) where
  U : Set G
  W : Set G
  a : ℝ
  window : Window F U W
  compact : IsCompact K
  fits : ∀ x ∈ K, Fits F U W x
  count : Constant μ F r U W a
  eq : ∀ x ∈ K, sign (r x) = a

theorem patch (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet K) (n : 0 < μ K) :
    ∃ B ⊆ K, IsCompact B ∧ 0 < μ B ∧ Nonempty (Patch μ F (signed e D F) B) := by
  obtain ⟨A,u,k,p,h⟩ := keep (p := fun x => pansuAt D F x ∧ signed e D F x ≠ 0) m n
    (((H.ae_pansu μ l).and j).mono fun _ q _ => q)
  obtain ⟨U,W,w,S,t,z,r,y⟩ := one_window e l k.measurableSet p h
  have a (x) (hx : x ∈ S) := LocalDegree.centred H (μ := μ) l w (y x hx)
    (h _ (t hx)).1 (h _ (t hx)).2
  obtain ⟨x,b⟩ := nonempty_of_measure_ne_zero r.ne'
  refine ⟨S,t.trans u,z,r,⟨⟨U,W,_,w,z,y,a x b,fun v q => ?_⟩⟩⟩
  have f := w.source.measurableSet
  have g := w.target.mem_nhds (y x b).target
  exact ((a v q).stable f g).unique ((a x b).stable f g)

theorem patches (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet K) :
    ∃ B : Set (Set G), B.Countable ∧ B.Pairwise Disjoint ∧
      (∀ L ∈ B, L ⊆ K ∧ IsCompact L ∧ Nonempty (Patch μ F (signed e D F) L)) ∧
      ∀ᵐ x ∂μ, x ∈ K → ∃ L ∈ B, x ∈ L :=
  packing m (fun _ _ => patch H l j)

end QINilpotent.PaperII.Area
