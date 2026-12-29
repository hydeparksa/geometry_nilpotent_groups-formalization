module

public import QINilpotent.PaperI.FibreCover.Uniform

/-! Decomposing a relation into homogeneous relations. -/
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

theorem sum_layers (x : L) : ∑ k ∈ Finset.range c, H.layer k x = x := by
  induction x using H.layer_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]
  | mem k x hx =>
    by_cases hk : k < c
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk),H.layer_eq hx]
      exact fun _ _ he => H.layer_zero he.symm hx
    · rw [H.higher_zero (le_of_not_gt hk),Submodule.mem_bot] at hx
      simp [hx]

include H T h in
theorem layer_map (n : ℕ) (x : L) :
    e.logHom d π h.cont (H.layer n x) = T.layer n (e.logHom d π h.cont x) := by
  let A := (e.logHom d π h.cont).toLinearMap
  have he (k : ℕ) : (stratum e i k).map A = stratum d j k :=
    map_stratum A LinearMap.id Function.surjective_id h.log
      (ExpChart.logHom_ad H.smooth T.smooth _ _ ) _
  induction x using H.layer_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mem k x hx =>
    have hz : e.logHom d π h.cont x ∈ stratum d j k :=
      he k ▸ Submodule.mem_map_of_mem hx
    by_cases hk : k = n
    · subst k
      rw [H.layer_eq hx,T.layer_eq hz]
    · rw [H.layer_zero hk hx,T.layer_zero hk hz,map_zero]

include H T h in
theorem ker_layer {x : L} (hx : π (e.exp x) = 1) (k : ℕ) :
    π (e.exp (H.layer k x)) = 1 := by
  have m : e.logHom d π h.cont x = 0 := (match_ker e d h.cont x).mp hx
  exact (match_ker e d h.cont _).mpr (show e.logHom d π h.cont (H.layer k x) = 0 by
    rw [layer_map H T h,m,map_zero])

end QINilpotent.PaperI.Geometry
