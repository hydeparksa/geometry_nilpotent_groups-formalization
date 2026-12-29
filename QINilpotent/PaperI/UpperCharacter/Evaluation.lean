module

public import QINilpotent.PaperI.UpperCharacter.Symbol

/-! Evaluation of the homogeneous row on the weak potential, including complexification of real coefficients. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open PaperII.FiniteType Estimates.ComplexPair

variable {ι κ Λ : Type} [Fintype ι]
    {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ}
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ι → ℝ) (u : Family e μ)
local notation "∂₀" => letter H v

theorem clock_evaluate :
    evaluate (operators μ H v) (fun _ => ofReal u) (clockRow a) =
      ofReal (∂₀ .clock u - ∑ j : ι, a j • ∂₀ (.space (some j)) (∂₀ (.space (some j)) u)) := by
  simp only [clockRow,map_sub,_root_.map_sum,map_smul,evaluate_term,word_cons,word_nil,
    mul_apply_eq_comp,one_apply_eq_self,operators,extend_real,letter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  apply ComplexPair.ext
  intro w
  rw [part_smul,part_real,ofReal_part,ofReal_part,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,mul_comm,smul_smul]

end QINilpotent.PaperI.Upper
