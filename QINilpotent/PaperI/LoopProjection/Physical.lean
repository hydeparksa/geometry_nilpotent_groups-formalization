module

public import QINilpotent.PaperI.LoopProjection.Bounds

/-! Comparison on the free list deduced from powers in the original group. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {A W : Type*} [Group A] [MetricSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {a : ExpChart A W} {σ : DyadicLaw A} {b : ℝ} {P : A →* A}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] W} {δ : Dilations A} {c : ℕ} (H : Stratified a δ i c) (v : Basis Bool ℝ V)
    (l : Letters σ a (fun j => i (v j)) (travel b)) (π : Projection a (fun j => i (v j)) P)
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {r : A →* G}
    (space : ∀ t : ℝ, r (a.exp (t • i (v true))) = e.exp (t • X))
    (time : ∀ t : ℝ, r (a.exp (t • i (v false))) = e.exp (t • Y))
variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action A (Hilbert μ)}
    {R : Potential S T} {q : Dual ℝ U → G → ℝ≥0∞ → ℝ} {d : ℝ}
    (rows : ∀ l g p, size p (R.row l g) = q l (r g) p)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    (hX : X ∈ N) (hY : Y ∈ derived e N)
    (len : ∀ l, Length J (q l)) (rel : Relative e X Y b d) (hd : d ∈ Icc (2/3:ℝ) 1)
    (raw : ∀ l, PowerOn J (q l) 1) (into : ∀ g, r g ∈ J)
    {ι : Type*} [Fintype ι] (f : Flag.Frame T ι)
    (w : ∀ i, PowerOn J (q (reading f i)) (f.w i:ℝ))
    (p : ∀ i, RayPower e (q (reading f i)) X (2*(f.w i:ℝ)/3))

include H l π space time rows C m hX hY len rel hd raw into w p

theorem physical_comparison [IsProbabilityMeasure μ] : Comparison π f σ d R := by
  have hd' : 0 ≤ d := by linarith [hd.1]
  refine comparison π f ⟨hd',hd.2⟩ ?_ ?_ ?_ ?_
  · intro j
    exact projected_row H v l π space (rows j) ((raw j).ray m hX zero_le_one)
  · intro j
    simpa only [mul_one] using difference_row H v l π space time (rows j) C m hX hY
      (len j) rel hd' zero_le_one (raw j) into
  · intro i
    have h : 0 ≤ (f.w i:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1])
    refine projected_row H v l π space (rows _) ((p i).raise ?_)
    unfold fee
    nlinarith [hd.1]
  intro i
  have h : 0 ≤ (f.w i:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1])
  exact difference_row H v l π space time (rows _) C m hX hY (len _) rel hd' h (w i) into

end QINilpotent.PaperI.Loops
