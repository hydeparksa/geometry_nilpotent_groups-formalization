module

public import QINilpotent.PaperI.OrderedSymbol.Eliminate

/-! Character calculation for a derivative in an arbitrary horizontal
direction and a scalar measurement of one vector-valued unknown. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Ordered FiniteType ComplexPair Scaling

variable {U Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Z] [Module ℝ Z] (T : Triple U Z)
    {α κ : Type*} [Fintype α] [Fintype κ]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    (b : Basis κ ℝ (Dual ℝ Z)) (M : Dual ℝ Z →ₗ[ℝ] Family e μ)
    (χ : α → ℂ) (z : κ → ℂ)

omit [Fintype α] in
theorem row_measure (a : α) (q : Dual ℝ Z) :
    Pair H v (fun _ => 1) (fun k => M (b k)) χ z
      (letter H v a (M q)) (χ a * b.constr ℝ z q) := by
  rw [← b.sum_repr q]
  simp only [_root_.map_sum,map_smul,Basis.constr_basis,Finset.mul_sum,mul_smul_comm]
  exact Pair.sum _ fun k _ => (Pair.first a k rfl).smul _

theorem row_frequency (a : V) (q : Dual ℝ Z) :
    Pair H v (fun _ => 1) (fun k => M (b k)) χ z
      (D (stratifiedLaw H) (i a) (M q)) (v.constr ℝ χ a * b.constr ℝ z q) := by
  rw [← v.sum_repr a]
  simp only [_root_.map_sum,map_smul,Basis.constr_basis,Finset.sum_mul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_mul_assoc]
  exact Pair.sum _ fun j _ => (row_measure H v b M χ z j q).smul _

end Kernels

end QINilpotent.PaperI
