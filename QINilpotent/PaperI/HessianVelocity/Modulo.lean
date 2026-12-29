module

public import QINilpotent.PaperI.HessianVelocity.Moment

/-! On the second ideal the logarithmic differential changes a velocity only in weight four. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)

include D

theorem tangent_mem {N B : Submodule ℝ M} (hN : d.closedUnder N)
    (hB : ∀ ⦃x⦄, x ∈ N → ∀ ⦃y⦄, y ∈ N → d.ad x y ∈ B)
    {s Y Z u : M} (hs : s ∈ N) (hZ : Z ∈ N) (hu : u ∈ N) (delta : u - (Z-Y) ∈ B) :
    d.Ad (d.exp s) Z - d.dexp (-s) u - Y ∈ B := by
  have ha := D.Ad_mod hN hB hs hZ 1
  rw [one_smul] at ha
  have he := D.dexp_mod hN hB (N.neg_mem hs) hu
  convert B.sub_mem (B.sub_mem ha he) delta using 1
  abel

theorem psi_second {B : Submodule ℝ M} (hB : d.ideal B) {p : Dual ℝ M}
    (kill : ∀ a ∈ B, ∀ b ∈ B, p (d.ad a b) = 0)
    {K w : M} (hK : K ∈ B) (hw : w ∈ B) : p (d.psi K w) = p w := by
  have he := D.dexp_mod hB.closedUnder (M := LinearMap.ker p)
    (fun a ha b hb => kill a ha b hb) hK (Cocycle.psi_mem D hB K hw)
  rw [ExpChart.dexp_psi D.smooth,LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  exact he.symm

end QINilpotent.PaperI.Powers
