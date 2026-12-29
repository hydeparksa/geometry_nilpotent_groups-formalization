module

public import QINilpotent.PaperI.MovingProduct.Absorb

/-! All estimates needed to telescope any ordered collection of factors. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
    (χ φ : Kernel W.e) (X : ι → V) (F : ι → W.G → ℝ)

structure Bounds (φ : Kernel W.e) (X : ι → V) (F : ι → W.G → ℝ)
    (κ K : ℝ) : Prop where
  pos : 0 < κ
  one : 1 ≤ K
  cont : ∀ i, Continuous (F i)
  approx : ∀ i r, 1 ≤ r → ∀ x, |smoothAt W μ φ r (F i) x - F i x| ≤ K * r
  bound : ∀ i r, 1 ≤ r → ∀ x, |grad W μ φ r (X i) (F i) x| ≤ K
  first : ∀ i j r, 1 ≤ r → ∀ x, |mixed W μ φ r (X i) (X j) (F i) x| ≤ K/r
  earlier : ∀ i j, i < j → ∀ r, 1 ≤ r → ∀ x, |mixed W μ φ r (X i) (X j) (F i) x| ≤ K/r^(1+κ)

noncomputable def joint (R : ℝ) (q : ι → ℝ) :=
  weight W μ χ R (fun x => ∏ i, grad W μ φ (q i) (X i) (F i) x)

structure Jump (q u : ι → ℝ) (R κ L δ : ℝ) : Prop where
  outer : 0 < R
  low : ∀ i, 1 ≤ q i
  high : ∀ i, q i ≤ u i
  size : ∀ i, u i ≤ L * q i
  lip : 1 ≤ L
  nonneg : 0 ≤ δ
  boundary : ∀ i, q i / R ≤ δ
  before : ∀ i j, j < i → q i / (q j)^(1+κ) ≤ δ
  after : ∀ i j, i < j → q i / q j ≤ δ

theorem upper_constant {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, f i ≤ B := by
  obtain ⟨B,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 B,le_max_left _ _,fun i => (h (mem_range_self i)).trans (le_max_right _ _)⟩

theorem raise_div {x y u v δ : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hy : 0 < y)
    (hx : y ≤ x) {q : ℝ} (hq : 0 < q) (h : q/y ≤ δ) : u/x ≤ v * (δ/q) := by
  have he : x⁻¹ ≤ δ/q := by
    rw [le_div_iff₀ hq]
    exact (by rw [← div_eq_inv_mul]; exact (div_le_div_of_nonneg_left hq.le hy hx).trans h)
  rw [div_eq_mul_inv]
  exact mul_le_mul hv he (inv_pos.mpr (hy.trans_le hx)).le (hu.trans hv)

end QINilpotent.PaperI.Moving
