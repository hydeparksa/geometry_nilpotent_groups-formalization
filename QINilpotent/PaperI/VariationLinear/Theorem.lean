module

public import QINilpotent.PaperI.VariationLinear.Difference

/-! When the horizontal variation is linear, evaluation at a pure triple is precisely the infinitesimal action on the tensor. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable (m : Motion U l B u) [IsIsometricSMul G G]
variable (A : V →ₗ[ℝ] V) (hu : ∀ x, u x = A (H.horizontal.p x))

theorem comparison_pure {w : List V} {x y z : V}
    (hw : wordPoint H w = e.exp (H.tensor.T x y z)) (n : ℕ) :
    (m.comparison A hu).top n w =
      H.tensor.T (A x) (m.perturbed A n y) (m.perturbed A n z) +
      H.tensor.T (m.A n x) (A y) (m.perturbed A n z) +
      H.tensor.T (m.A n x) (m.A n y) (A z) := by
  rw [top,relative,m.comparison_travel,hw,model,third]
  change (m.ε n)⁻¹ • H.truncation.z ((U.act (m.A n) _)⁻¹ * U.act (m.perturbed A n) _) = _
  rw [map_pure,map_pure,pure_sub,pure_value]
  exact triple_diff H.tensor A (m.A n) _ _ _ (m.pos n)

variable {m A}
include hu in
theorem Reads.pure {Y : List V → V →L[ℝ] L} {Z : List V → L} (h : m.Reads Y Z)
    {w : List V} {x y z : V} (hw : wordPoint H w = e.exp (H.tensor.T x y z)) :
    Z w = H.tensor.T (A x) (B y) (B z) + H.tensor.T (B x) (A y) (B z) +
      H.tensor.T (B x) (B y) (A z) := by
  obtain ⟨Y',Z',h'⟩ := (m.comparison A hu).limits
  obtain ⟨_,eq⟩ := h.unique h'
  rw [eq]
  have h₁ := triple_limit H.tensor (tendsto_const_nhds (x := A x))
    (m.perturbed_limit A y) (m.perturbed_limit A z)
  have h₂ := triple_limit H.tensor (m.columns x) (tendsto_const_nhds (x := A y))
    (m.perturbed_limit A z)
  have h₃ := triple_limit H.tensor (m.columns x) (m.columns y) (tendsto_const_nhds (x := A z))
  exact tendsto_nhds_unique_of_eventuallyEq (h' w).2 ((h₁.add h₂).add h₃)
    (Eventually.of_forall (m.comparison_pure A hu hw))

end Motion

end QINilpotent.PaperI.Geometry.Variation
