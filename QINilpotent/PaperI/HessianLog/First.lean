module

public import QINilpotent.PaperI.HessianLog.Log

/-! The comparison has zero first layer, and continues by the exact logarithmic step. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open LieSubmodule

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    {N : Submodule ℝ M} {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}
    (h : LayerPair d N p q B) {s : U →ₗ[ℝ] M}
    (hs : ∀ v, s v ∈ N) (inv : ∀ v, p (s v) = v)
    {a b Y Z : M} (ha : a ∈ N) (hb : b ∈ N) (hY : Y ∈ N) (hZ : Z ∈ N)

include D h ha hb

include hs inv in
theorem comparison_first :
    comparison d (s.comp p) a b ∈ N ∧ p (comparison d (s.comp p) a b) = 0 := by
  have hn := D.product_mem h.ideal.closedUnder (N.neg_mem ha) hb
  have hu := N.neg_mem (hs (p (b-a)))
  refine ⟨D.product_mem h.ideal.closedUnder hn hu,?_⟩
  rw [comparison,LinearMap.comp_apply,h.first D hn hu,h.first D (N.neg_mem ha) hb,
    map_neg,map_neg,inv,map_sub]
  abel

include hY hZ in
theorem delta_add :
    p (d.product (b,Z) - d.product (a,Y)) = p (b-a) + p (Z-Y) := by
  rw [map_sub,h.first D ha hY,h.first D hb hZ,map_sub,map_sub]
  abel

include hY hZ in
theorem log_step (s : U →ₗ[ℝ] M) :
    comparison d (s.comp p) (d.product (a,Y)) (d.product (b,Z)) =
      step d (comparison d (s.comp p) a b) (s (p (b-a))) Y Z (s (p (Z-Y))) := by
  apply comparison_step
  simp only [LinearMap.comp_apply,delta_add D h ha hb hY hZ,map_add]

end QINilpotent.PaperI.Powers
