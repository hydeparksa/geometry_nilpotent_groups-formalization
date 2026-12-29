module

public import QINilpotent.PaperI.WordLift.Theorem
public import QINilpotent.PaperI.FirstVelocity.Ambient

/-! The chosen homogeneous metric and its first projection on an ordinary graded group. -/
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

@[instance_reducible] noncomputable def gradedMetric : MetricSpace P.Point := (graded P).metric
attribute [local instance] gradedMetric

theorem graded_left : IsIsometricSMul P.Point P.Point := (graded P).left

theorem graded_dil {r : ℝ} (hr : 0 < r) (x : L) :
    (graded P).dilations.linear P.chart r x = P.dil r x := by
  apply P.chart.exp.injective
  rw [Dilations.linear_exp _ P.chart hr]
  exact graded_scale P hr x

theorem graded_layer (k : ℕ) (x : L) : (graded P).stratified.layer k x = P.pr k x := by
  let S := (graded P).stratified
  induction x using S.layer_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mem j x hx =>
    have hh (n : ℕ) (hne : j ≠ n) : P.pr n x = 0 := by
      have h := P.pr_dil 2 n x
      rw [← graded_dil P (by norm_num : (0:ℝ) < 2),S.weight hx (by norm_num),map_smul] at h
      have ne : (2:ℝ)^(j+1) ≠ 2^(n+1) :=
        (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne (by omega)
      exact (smul_eq_zero.mp (show ((2:ℝ)^(j+1)-2^(n+1)) • P.pr n x = 0 by
        rw [sub_smul,h,sub_self])).resolve_left (sub_ne_zero.mpr ne)
    by_cases hj : j = k
    · subst k
      rw [S.layer_eq hx]
      conv => lhs; rw [← P.sum x]
      rw [Finset.sum_eq_single j]
      · exact fun n _ he => hh n he.symm
      · intro he
        exact P.pr_stop (le_of_not_gt (mt Finset.mem_range.mpr he)) _
    · rw [S.layer_zero hj hx,hh k hj]

theorem graded_first (x : L) :
    (graded P).stratified.horizontal.p (P.coord x) = P.project 0 x :=
  by
  change (graded P).stratified.horizontal.p (P.chart.exp x) = _
  rw [Stratified.horizontal_exp]
  exact Subtype.ext (((graded P).stratified.incl_first x).trans (graded_layer P 0 x))

end QINilpotent.PaperI.Geometry
