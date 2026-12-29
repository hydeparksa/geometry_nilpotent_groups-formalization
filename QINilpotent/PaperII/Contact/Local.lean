module

public import QINilpotent.Common.RelativeVelocity
public import QINilpotent.PaperII.Differentiation.Vertical

/-! Local Lipschitz regularity of logarithms. First use the
homogeneity of each layer at the identity, then smoothness of the
product to move the estimate to any given point. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

omit [IsIsometricSMul G G] in
include H in
theorem log_at_one : ∃ K : ℝ≥0, ∀ g : G, dist g 1 ≤ 1 →
    ‖e.exp.symm g‖ ≤ (K : ℝ) * dist g 1 := by
  have bounds (j : ℕ) := homogeneous_bound (j := j+1) (D := D)
    (f := fun g => H.layer j (e.exp.symm g))
    ((H.layer j).continuous_of_finiteDimensional.comp e.exp.symm.continuous)
    (by rw [← e.zero,e.exp.symm_apply_apply,map_zero])
    (fun r hr g => by rw [log_scale hr,H.layer_scale _ hr])
  choose K hK using bounds
  refine ⟨∑ j ∈ Finset.range c, K j,fun g hg => ?_⟩
  rw [← H.sum_layers (e.exp.symm g),NNReal.coe_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (hK j g).trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one dist_nonneg hg (Nat.succ_ne_zero _)) (K j).coe_nonneg))

include H in
theorem log_local : LocallyLipschitz e.exp.symm := by
  obtain ⟨K,bd⟩ := H.log_at_one
  intro x
  let q (p : G × G) := (e.exp.symm p.1,e.exp.symm (p.1⁻¹*p.2))
  have cq : Continuous q := (e.exp.symm.continuous.comp continuous_fst).prodMk
    (e.exp.symm.continuous.comp (continuous_fst.inv.mul continuous_snd))
  obtain ⟨M,U,hU,l⟩ := (H.smooth.of_le (m := 1) (by simp)).locallyLipschitz (q (x,x))
  have near : {p : G × G | q p ∈ U ∧ dist (p.1⁻¹*p.2) 1 < 1} ∈ 𝓝 (x,x) := by
    change (q ⁻¹' U ∩ {p : G × G | dist (p.1⁻¹*p.2) 1 < 1}) ∈ 𝓝 (x,x)
    refine inter_mem (show q ⁻¹' U ∈ 𝓝 (x,x) from (cq.tendsto (x,x)) hU) ?_
    have c := ((continuous_fst.inv.mul continuous_snd).dist continuous_const :
      Continuous (fun p : G × G => dist (p.1⁻¹*p.2) 1))
    exact c.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp near
  refine ⟨M*K,s ∩ t,inter_mem hs ht,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have pair (a b : G) (ha : a ∈ s) (hb : b ∈ t) :=
    show q (a,b) ∈ U ∧ dist (a⁻¹*b) 1 < 1 from hst (Set.mk_mem_prod ha hb)
  have st := pair y z hy.1 hz.2
  have eq (a b : G) : e.product (q (a,b)) = e.exp.symm b := by simp [q,ExpChart.product]
  have lip := l.dist_le_mul (q (y,y)) (pair y y hy.1 hy.2).1 (q (y,z)) st.1
  have dd : dist (q (y,y)) (q (y,z)) = ‖e.exp.symm (y⁻¹*z)‖ := by
    simp only [q,Prod.dist_eq,dist_self,inv_mul_cancel,← e.zero,e.exp.symm_apply_apply,
      dist_zero_left,max_eq_right (norm_nonneg _)]
  rw [eq,eq,dd] at lip
  have dy : dist (y⁻¹*z) 1 = dist y z := by
    rw [← dist_mul_left y,mul_inv_cancel_left,mul_one,dist_comm]
  rw [NNReal.coe_mul,mul_assoc,← dy]
  exact lip.trans (mul_le_mul_of_nonneg_left (bd _ st.2.le) M.coe_nonneg)

def displacement (e : ExpChart G L) (F : G → G) (x : G) := e.exp.symm (x⁻¹ * F x)

include H in
theorem displacement_local {F : G → G} (hf : LocallyLipschitz F) :
    LocallyLipschitz (displacement e F) := by
  have eq : displacement e F = e.product ∘ fun x => (-e.exp.symm x,e.exp.symm (F x)) := by
    funext x
    simp [displacement,ExpChart.product,e.neg]
  rw [eq]
  exact (H.smooth.of_le (m := 1) (by simp)).locallyLipschitz.comp (H.log_local.neg.prodMk (H.log_local.comp hf))

end QINilpotent.PaperII.Stratified
