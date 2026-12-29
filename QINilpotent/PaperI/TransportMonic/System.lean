module

public import QINilpotent.PaperI.TransportMonic.Rows

/-! The system on an equal-length list. Once the distinguished frequency vanishes, each surviving frequency tests all coordinates. -/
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
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : E →ₗ[ℝ] Family e μ} {b : Basis κ ℝ E} [Fintype κ]

def Edges (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (K : E →ₗ[ℝ] Family e μ) (Y : α) : Prop :=
  ∀ j X, ∃ Z, High (Square μ) ν (letter H v j (K X) - letter H v Y (K Z))

def system (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (K : E →ₗ[ℝ] Family e μ) (b : Basis κ ℝ E) : Set (Row α κ) :=
  {r | (grading (fun _ => 1) (fun _ => 1)).pure 2 r ∧
    evaluate (operators μ H v) (fun k => ofReal (K (b k))) r ∈ complexHigh e μ ν (squareCosts μ)}

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem letter_pair (H : Stratified e δ i c) (v : Basis α ℝ V)
    (K : E →ₗ[ℝ] Family e μ) (b : Basis κ ℝ E) (j : α) (X : E) (χ : α → ℂ) (z : κ → ℂ) :
    Pair H v (fun _ => 1) (fun k => K (b k)) χ z (letter H v j (K X))
      (∑ k, b.coord k X • (χ j * z k)) := by
  have p := Pair.sum (H := H) (v := v) (b := fun _ => 1)
    (u := fun k => K (b k)) (χ := χ) (z := z) Finset.univ
    (fun k _ => (Pair.first j k rfl).smul (b.coord k X))
  have eq : ∑ k, b.coord k X • letter H v j (K (b k)) = letter H v j (K X) := by
    conv_rhs => rw [← b.sum_repr X]
    simp only [_root_.map_sum,map_smul,Basis.coord_apply]
  rwa [eq] at p

omit [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν] in
theorem Edges.restricted (h : Edges H v ν K Y) (b : Basis κ ℝ E) :
    Restricted {Y} (system H v ν K b) := by
  intro χ hn hz z hZ
  obtain ⟨j,hj⟩ : ∃ j, χ j ≠ 0 := Function.ne_iff.mp hn
  funext k
  obtain ⟨x,hx⟩ := h j (b k)
  have p := (Pair.first (H := H) (v := v) (b := fun _ => 1)
    (u := fun k => K (b k)) (χ := χ) (z := z) j k rfl).sub
      (letter_pair H v K b Y x χ z)
  obtain ⟨r,hr,er,sr⟩ := p
  have eq := hZ r ⟨hr,by rw [er]; exact (real_high_iff (squareCosts μ)).mpr hx⟩
  rw [sr] at eq
  simp only [hz Y rfl,zero_mul,smul_zero,Finset.sum_const_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left hj

end QINilpotent.PaperI.Transport
