module

public import QINilpotent.PaperI.GradedNorm.Compare

/-! Moving points at arbitrary positive inverse scales, with convergence of the rescaled displacements. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {u v : I → G} {x y : L}

def Views (P : Split C) (l : Filter I) (t : I → ℝ) (u : I → G) (x : L) :=
  Tendsto (fun j => P.dil (t j) (e.exp.symm (u j))) l (𝓝 x)

variable {P}

omit [FiniteDimensional ℝ L] in
theorem views_one (P : Split C) (l : Filter I) (t : I → ℝ) :
    Views P l t (fun _ => 1) 0 := by
  simp only [Views,e.exp.symm_apply_eq.mpr e.zero.symm,map_zero]
  exact tendsto_const_nhds

omit [FiniteDimensional ℝ L] in
theorem Views.inverse (h : Views P l t u x) : Views P l t (fun j => (u j)⁻¹) (-x) := by
  unfold Views at *
  have he (g : G) : e.exp.symm g⁻¹ = -(e.exp.symm g) := by
    rw [Homeomorph.symm_apply_eq,e.neg,e.exp.apply_symm_apply]
  simp only [he,map_neg]
  exact h.neg

include ht

omit [FiniteDimensional ℝ L] in
theorem views_arg (P : Split C) (x : L) : Views P l t (fun j => Cocycle.arg P (t j) x) x := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
  rw [Cocycle.arg,e.exp.symm_apply_apply,P.cancel (show 0 < t j from hj).ne']

theorem Views.mul (a : Views P l t u x) (b : Views P l t v y) :
    Views P l t (fun j => u j * v j) (P.prod 0 x y) := by
  unfold Views at *
  have h := (P.polynomial.continuous.tendsto (0,x,y)).comp
    ((tendsto_nhdsWithin_iff.mp ht).1.prodMk_nhds (a.prodMk_nhds b))
  apply h.congr'
  filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
  simp only [Function.comp_apply,P.prod_scale (show 0 < t j from hj).ne',
    ExpChart.product,e.exp.apply_symm_apply]

theorem Views.gauge (a : Views P l t u x) :
    Tendsto (fun j => t j * extent P (u j)) l (𝓝 (Geometry.gauge P x)) := by
  apply ((gauge_cont P).continuousAt.tendsto.comp a).congr'
  filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
  exact gauge_dil P (show 0 < t j from hj) _

theorem Views.between (a : Views P l t u x) (b : Views P l t v y) :
    Tendsto (fun j => t j * extent P ((u j)⁻¹*v j)) l (𝓝 (Geometry.between P x y)) :=
  (a.inverse.mul ht b).gauge ht

end QINilpotent.PaperI.Geometry
