module

public import QINilpotent.PaperI.KernelSymbol.Injective

/-! Paper I §15, eq:commonM. The character criterion accepts the entire
set of homogeneous high relations. Choosing a finite basis of equations
is therefore optional. -/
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

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]
include v b

theorem commonM (q : Dual ℝ Z) : High (Square μ) ν (M q) := by
  let C := squareCosts μ
  let S := {r : Row α κ | (grading (fun _ => 1) (fun _ => 1)).pure 2 r ∧
    evaluate (operators μ H v) (fun k => ofReal (M (b k))) r ∈ complexHigh e μ ν C}
  have hom : Graded (fun _ => 1) (fun _ => 1) S := fun _ h => ⟨2,h.1⟩
  have inj : injectiveSymbols S := by
    intro χ hc z hz
    refine homogeneous H v b M χ z ν B P covers rows hc ?_
    rintro w a ⟨r,hr,er,sr⟩ hw
    rw [← sr]
    exact hz r ⟨hr,by rw [er]; exact (real_high_iff C).mpr hw⟩
  have K := character_real H C v (fun _ => one_pos) hom inj
    (f := fun k => M (b k)) (fun _ h => h.2)
  rw [← b.sum_repr q,_root_.map_sum]
  exact High.sum C _ (fun j _ => by rw [map_smul]; exact (K j).smul C _)

end Kernels

end QINilpotent.PaperI
