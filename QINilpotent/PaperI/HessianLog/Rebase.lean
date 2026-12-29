module

public import QINilpotent.PaperI.HessianLog.First

/-! The exact change of the second reading on concatenation, including the half bracket. -/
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

include hs inv

theorem comparison_second :
    q (comparison d (s.comp p) a b) =
      Scaling.corrected p q B (p a) b - q a - q (s (p (b-a))) := by
  have hn := D.product_mem h.ideal.closedUnder (N.neg_mem ha) hb
  have hu := N.neg_mem (hs (p (b-a)))
  have eq : p (d.product (-a,b)) = p (b-a) := by
    rw [h.first D (N.neg_mem ha) hb,map_neg,map_sub]
    abel
  have zz : B (p (b-a)) (p (b-a)) = 0 := by
    linarith [h.skew (p (b-a)) (p (b-a))]
  rw [comparison,LinearMap.comp_apply,h.second D hn hu,eq,map_neg p,inv,map_neg,map_neg,zz,
    h.second D (N.neg_mem ha) hb,Scaling.corrected]
  simp only [map_neg,LinearMap.neg_apply]
  ring

include hY hZ in
theorem comparison_rebase :
    q (comparison d (s.comp p) (d.product (a,Y)) (d.product (b,Z))) =
      q (comparison d (s.comp p) a b) + q (comparison d (s.comp p) Y Z) +
        B (p (b-a)) (p Y + (1/2 : ℝ) • p (Z-Y)) := by
  rw [comparison_second D h hs inv (D.product_mem h.ideal.closedUnder ha hY)
    (D.product_mem h.ideal.closedUnder hb hZ),comparison_second D h hs inv ha hb,
    comparison_second D h hs inv hY hZ,delta_add D h ha hb hY hZ,
    h.first D ha hY,h.equation D hb hZ,h.second D ha hY]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end QINilpotent.PaperI.Powers
