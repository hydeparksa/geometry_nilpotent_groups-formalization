module

public import QINilpotent.PaperI.PowerSlow.Rows
public import QINilpotent.Common.DexpThree

/-! The adjoint expansion through weight three on a subalgebra, applied only to the scalar reading in question. -/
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

theorem adjoint_three (t : ℝ) :
    p (d.Ad (d.exp (t • x)) y) =
      p y + t • p (d.ad x y) + (t^2/2) • p (d.ad x (d.ad x y)) := by
  let f := fun t : ℝ => d.Ad (d.exp (t • x)) y
  have unit : f 0 = y := by simp [f,d.zero,d.Ad_one]
  have der (q : M →L[ℝ] ℝ) (s : ℝ) :
      HasDerivAt (fun r => q (f r)) (q (d.ad x (f s))) s :=
    q.hasFDerivAt.comp_hasDerivAt s (ExpChart.Ad_deriv D.smooth x y s)
  let q := p.toContinuousLinearMap.comp (d.ad x)
  let r := q.comp (d.ad x)
  have hc (s : ℝ) : r (f s) = r y := by
    have dd (w : ℝ) : HasDerivAt (fun z => r (f z)) 0 w := by
      rw [← kill x hx x hx x hx (f w) (D.Ad_mem hN hx hy w)]
      exact der r w
    simpa only [unit,smul_zero,add_zero] using primitive_constant dd s
  have hb (s : ℝ) : q (f s) = q y + s • r y := by
    have dd (w : ℝ) : HasDerivAt (fun z => q (f z)) (r y) w := by
      rw [← hc w]
      exact der q w
    simpa only [unit] using primitive_constant dd s
  have hd (s : ℝ) : HasDerivAt (fun z => p (f z)) (q y + s • r y) s := by
    rw [← hb s]
    exact der p.toContinuousLinearMap s
  simpa only [unit] using! primitive_linear hd t

end QINilpotent.PaperI.Powers
