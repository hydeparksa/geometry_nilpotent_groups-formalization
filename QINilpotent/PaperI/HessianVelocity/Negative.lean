module

public import QINilpotent.PaperI.HessianVelocity.Adjoint

/-! The contribution from differentiating the final exponential. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open scoped ContDiff

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {N : Submodule ℝ M} (hN : d.closedUnder N) (p : Dual ℝ M)
    (kill : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ∀ z ∈ N, p (d.ad a (d.ad b (d.ad c z))) = 0)
    {x y : M} (hx : x ∈ N) (hy : y ∈ N)

include D hN kill hx hy

theorem dexp_negative :
    p (d.dexp (-x) y) =
      p y + (1/2 : ℝ) • p (d.ad x y) + (1/6 : ℝ) • p (d.ad x (d.ad x y)) := by
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => p (d.dexp (t • -x) (t • y)))
      (p y + s • p (d.ad x y) + s^2 • ((1/2 : ℝ) • p (d.ad x (d.ad x y)))) s := by
    have dd := p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (ExpChart.dexp_variation D.smooth (-x) y s)
    change HasDerivAt (fun t : ℝ => p (d.dexp (t • -x) (t • y)))
      (p (d.Ad (d.exp (s • - -x)) y)) s at dd
    simp only [neg_neg] at dd
    rw [adjoint_three D hN p kill hx hy] at dd
    convert dd using 1
    module
  have eq := primitive_quadratic h 1
  simp only [zero_smul,map_zero,one_smul] at eq
  rw [eq]
  module

end QINilpotent.PaperI.Powers
