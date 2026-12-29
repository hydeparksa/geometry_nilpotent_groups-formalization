module

public import QINilpotent.PaperI.FibreDegree.Diagonal

/-! Conjugating a relation leaves the second component of its image unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {F : G → N} (hf : LipschitzWith K F)
    (one : F 1 = 1) (left : ∀ a, π a = 1 → ∀ x, F (a*x) = F a * F x)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V]

include H T h

omit [FiniteDimensional ℝ V] in
theorem second_conj {x : G} (hx : π x = 1) (y : G) :
    H.layer 1 (e.exp.symm (y*x*y⁻¹)) = H.layer 1 (e.exp.symm x) := by
  have hh : H.first (e.exp.symm x) = 0 := by
    change H.horizontal.p x = 0
    exact (h.horizontal T H x).symm.trans (by rw [hx,T.horizontal.one])
  have hy : e.exp.symm x ∈ filtration e i 1 := by
    have hh' := H.tail_mem (H.base (e.exp.symm x))
    rwa [← H.incl_first,hh,map_zero,sub_zero] at hh'
  have hq := H.layer_vanish (H.Ad_difference (H.base (e.exp.symm y)) hy)
    (q := 1) (by decide)
  rw [map_sub,sub_eq_zero,e.exp.apply_symm_apply] at hq
  have he : e.exp.symm (y*x*y⁻¹) = e.Ad y (e.exp.symm x) := by
    apply e.exp.injective
    rw [e.exp.apply_symm_apply,e.exp_Ad,e.exp.apply_symm_apply]
  rwa [he]

include hf one left in
theorem second_fixed {x : G} (hx : π x = 1) (y : G) :
    T.truncation.w (F (y*x*y⁻¹)) = T.truncation.w (F x) := by
  have hc : π (y*x*y⁻¹) = 1 := by rw [map_mul,map_mul,hx,map_inv,mul_one,mul_inv_cancel]
  ext v
  change T.second (d.exp.symm (F _)) v = T.second (d.exp.symm (F _)) v
  rw [T.second_eval,T.second_eval,matched_layer H T h hf one left 1 hc,
    second_conj H T h hx,← matched_layer H T h hf one left 1 hx]

end QINilpotent.PaperI.Geometry
