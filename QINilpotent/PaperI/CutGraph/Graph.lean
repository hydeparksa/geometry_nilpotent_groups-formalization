module

public import QINilpotent.PaperI.CutGraph.Shift

/-! The derivative of the orbit average, obtained by skewness on smooth test vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable {x : E} {d : L →ₗ[ℝ] E}
variable [CompleteSpace E] [FiniteDimensional ℝ L]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (hS : S.Strong) (law : smoothLaw e) (h : S.Graph e x d) (φ : Test e univ)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem test_vector (z : E) {f : G → E} (hf : Continuous f) :
    ⟪z,∫ g, φ.val g • f g ∂μ⟫ = ∫ g, φ.val g * ⟪z,f g⟫ ∂μ := by
  have hi : Integrable (fun g => φ.val g • f g) μ :=
    ((test_cont φ).smul hf).integrable_of_hasCompactSupport
      ((test_compact φ).smul_right (f' := f))
  have hh := (innerSL ℝ z).integral_comp_comm hi
  change (∫ g, ⟪z,φ.val g • f g⟫ ∂μ) = ⟪z,_⟫ at hh
  simpa only [real_inner_smul_right] using hh.symm

include hS law h

theorem Graph.diff_avg (a : L) : S.D e a (avg μ φ x S) =
    ∫ g, φ.val g • S.moved e d a g ∂μ := by
  apply separate hS law
  intro u hu
  have hd := ((smooth_avg μ hS φ x law).hasD law a).skew (hu.hasD law a)
  rw [hd,real_inner_comm (S.D e a u),avg_inner μ hS,real_inner_comm u,
    test_vector μ φ u (hS.moved_cont a),← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [(hu.hasD law a).skew (h.shift a g),mul_neg,neg_neg]

theorem Graph.pair_avg (z : E) (a : L) : ⟪z,S.D e a (avg μ φ x S)⟫ =
    ∫ g, φ.val g * ⟪z,S.moved e d a g⟫ ∂μ := by
  rw [h.diff_avg μ hS law,test_vector μ φ z (hS.moved_cont a)]

end Action

end QINilpotent.PaperI.Cuts
