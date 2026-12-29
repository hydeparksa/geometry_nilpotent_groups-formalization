module

public import QINilpotent.PaperI.MovingCone.Limit

/-! For a uniform coarse upper bound, convergence to a graded map on expanding finite tests suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

open TopologicalSpace

theorem finite_approximation {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hu : DenseRange u) (x : X) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ n) ∧ Tendsto (fun n => u (k n)) atTop (𝓝 x) := by
  choose k hk hm using fun n : ℕ => Finset.exists_min_image (Finset.range (n+1))
    (fun j => dist x (u j)) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨k,fun n => Nat.le_of_lt_succ (Finset.mem_range.mp (hk n)),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := hu.exists_dist_lt x hε
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [dist_comm]
  exact (hm n j (Finset.mem_range.mpr (by omega))).trans_lt hj

theorem pointwise_of_tests {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    {F : ℕ → G → H} {A : ℝ}
    (upper : ∀ n x y, Controls P Q A (x⁻¹*y) ((F n x)⁻¹ * F n y))
    {u : ℕ → L} (hu : DenseRange u)
    (test : ∀ n, ∀ k ≤ n,
      dist (logAt Q (R n) (F n (e.exp (P.dil (R n) (u k))))) (Φ.map (u k)) < 1 / (n+1:ℝ)) :
    PointwiseLimit Φ R F := by
  intro x
  obtain ⟨k,hk,hx⟩ := finite_approximation hu x
  let y (n : ℕ) := e.exp (P.dil (R n) (u (k n)))
  have hy : Tendsto (fun n => logAt P (R n) (y n)⁻¹) atTop (𝓝 (-x)) := by
    refine hx.neg.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    rw [logAt_neg,logAt,show y n = _ from rfl,e.exp.symm_apply_apply,P.inv_cancel hn.ne']
  have hf : Tendsto (fun n => logAt Q (R n) (F n (y n))) atTop (𝓝 (Φ.map x)) := by
    have t := (Φ.map.continuous_of_finiteDimensional.tendsto _).comp hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have s : Tendsto (fun n : ℕ => 1 / (n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [s.eventually (gt_mem_nhds (half_pos hε)),
      (Metric.tendsto_nhds.mp t) _ (half_pos hε)] with n hn h
    exact (dist_triangle _ (Φ.map (u (k n))) _).trans_lt
      ((add_lt_add ((test n _ (hk n)).trans hn) h).trans_eq (add_halves ε))
  have ht := logAt_mul_limit P hr hy (logAt_arg hr x)
  rw [P.prod_neg] at ht
  have ht' := logAt_controls P hr Q (fun n => upper n (y n) _) ht
  have hl := logAt_mul_limit Q hr hf ht'
  rw [Q.prod_right] at hl
  exact hl.congr' (.of_forall fun _ => congrArg (logAt Q _) (mul_inv_cancel_left _ _))

end QINilpotent.PaperI.Moving
