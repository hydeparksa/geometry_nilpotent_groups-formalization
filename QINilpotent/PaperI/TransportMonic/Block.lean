module

public import QINilpotent.PaperI.TransportMonic.Separation

/-! The component of an eigenrow at a different eigenvalue must vanish. Only the exclusion on the distinguished derivative is used. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Estimates

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : E →ₗ[ℝ] Family e μ} [Finite α]

def Excludes (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (K : E →ₗ[ℝ] Family e μ) (Y : α) : Prop :=
  ∀ X, High (Square μ) ν (letter H v Y (K X)) → X = 0

noncomputable abbrev slopeSpace (H : Stratified e δ i c) (v : Basis α ℝ V) (μ : Measure Ω)
    (ν : Measure L) [IsAddHaarMeasure ν] (I Y : α) (a : ℝ) :=
  torsion (μ := μ) (squareCosts μ) H ν (i (v I) - a • i (v Y))

theorem Edges.off_block [Fintype κ]
    (h : Edges H v ν K Y) (e : Excludes H v ν K Y)
    (r : κ → ℝ) (u : κ → E) {a b : ℝ} (hb : b ≠ a)
    (hu : ∀ j, letter H v Y (K (u j)) ∈ slopeSpace H v μ ν I Y (r j))
    (hs : letter H v Y (K (∑ j, u j)) ∈ slopeSpace H v μ ν I Y a) :
    ∑ j ∈ Finset.univ.filter (fun j => b = r j), u j = 0 := by
  let f := fun j => letter H v Y (K (u j))
  let p := fun j => b = r j
  let s := Finset.univ.filter p
  let t := Finset.univ.filter (fun j => ¬ p j)
  apply e
  apply h.separate (I := I) (a := b)
  · rw [_root_.map_sum,_root_.map_sum]
    apply (slopeSpace H v μ ν I Y b).sum_mem
    intro j hj
    have eq : b = r j := (Finset.mem_filter.mp hj).2
    rw [eq]
    exact hu j
  · have eq : ∑ j ∈ s, f j = letter H v Y (K (∑ j, u j)) - ∑ j ∈ t, f j := by
      rw [eq_sub_iff_add_eq,_root_.map_sum,_root_.map_sum]
      exact Finset.sum_filter_add_sum_filter_not _ p f
    rw [_root_.map_sum,_root_.map_sum]
    change ∃ w, b ∉ w ∧ High (Square μ) ν (operatorWord μ H _ _ w (∑ j ∈ s, f j))
    rw [eq]
    exact annihilator t f r hs hb (fun j _ => hu j) (fun _ hj => (Finset.mem_filter.mp hj).2)

end QINilpotent.PaperI.Transport
