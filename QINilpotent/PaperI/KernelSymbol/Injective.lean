module

public import QINilpotent.PaperI.KernelSymbol.Pair
public import QINilpotent.PaperI.KernelRank.Sum

/-! The first derivatives in all generic kernel directions force a
nonzero real or complex character to annihilate the entire horizontal
space if any symbol value of the unknown is nonzero. -/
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
    [MeasurableSpace L] (ν : Measure L)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ U]
    (B : Dual ℝ Z →ₗ[ℝ] U →ₗ[ℝ] W)
    (P : V →ₗ[ℝ] U) (covers : P.range = pool B)
    (rows : ∀ q : Dual ℝ Z, Generic B q → ∀ a : V, P a ∈ (B q).ker →
      High (Square μ) ν (D (stratifiedLaw H) (i a) (M q)))
include B covers rows

theorem homogeneous (ne : χ ≠ 0)
    (test : Matches H v ν (fun _ => 1) (fun k => M (b k)) χ z) : z = 0 := by
  by_contra nz
  have zh : b.constr ℝ z ≠ 0 := by
    intro hz
    refine nz (funext fun k => ?_)
    exact (b.constr_basis ℝ z k).symm.trans (LinearMap.congr_fun hz _)
  have zero : v.constr ℝ χ = 0 := by
    apply preimage_detection (B := B) P covers zh
    intro q g qnz a ha
    exact (mul_eq_zero.mp (test (row_frequency H v b M χ z a q) (rows q g a ha))).resolve_right qnz
  exact ne (funext fun a => (v.constr_basis ℝ χ a).symm.trans (LinearMap.congr_fun zero _))

end Kernels

end QINilpotent.PaperI
