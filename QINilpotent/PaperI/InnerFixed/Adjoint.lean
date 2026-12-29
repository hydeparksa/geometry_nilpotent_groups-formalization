module

public import QINilpotent.PaperI.InnerLog.Actual

/-! Integrating a fixed vector modulo an invariant subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
namespace Cocycle
variable {N : Submodule ℝ M} (hN : d.ideal N)
include D hN

theorem Ad_fixed_mod {y : M} (hy : ∀ x : M, d.ad x y ∈ N) (g : H) :
    d.Ad g y - y ∈ N := by
  let x := d.exp.symm g
  have hh (t : ℝ) : d.ad x (d.Ad (d.exp (t • x)) y) ∈ N := by
    have he := Ad_ideal D hN (d.exp (t • x)) (hy x)
    rwa [ExpChart.Ad_ad D.smooth,d.Ad_line] at he
  have he := derivative_mem_submodule (ExpChart.Ad_deriv D.smooth x y) hh 1
  simpa only [one_smul,zero_smul,d.zero,d.Ad_one,x,d.exp.apply_symm_apply] using he

end Cocycle

end QINilpotent.PaperI.Scaling
