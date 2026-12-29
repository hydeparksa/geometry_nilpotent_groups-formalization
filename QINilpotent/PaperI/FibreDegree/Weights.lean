module

public import QINilpotent.PaperI.FibreDegree.Linear

/-! The Lipschitz bound at zero and infinity forces the correct degree on every homogeneous relation. -/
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
    {A : L →ₗ[ℝ] M} (ha : ∀ x, π (e.exp x) = 1 → d.exp.symm (F (e.exp x)) = A x)

theorem layer_bound (k : ℕ) :
    ∃ B : ℝ≥0, ∀ x : N, ‖T.layer k (d.exp.symm x)‖ ≤ B * dist x 1 ^ (k+1) := by
  have : LocallyCompactSpace N := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  refine homogeneous_bound (D := D') (f := fun x => T.layer k (d.exp.symm x))
    ((T.layer k).continuous_of_finiteDimensional.comp d.exp.symm.continuous)
    (by rw [← d.zero,d.exp.symm_apply_apply,map_zero]) (fun r hr x => ?_)
  rw [Stratified.log_scale hr,T.layer_scale _ hr]

include H h hf one ha in
omit [FiniteDimensional ℝ L] in
theorem off_degree {n k : ℕ} (hn : n ≠ k) {x : L} (hx : x ∈ stratum e i n)
    (he : π (e.exp x) = 1) : T.layer k (A x) = 0 := by
  obtain ⟨B,hB⟩ := layer_bound T k
  apply norm_eq_zero.mp
  apply compare_degrees (Nat.succ_ne_succ_iff.mpr hn) (C := B * (K * dist (e.exp x) 1)^(k+1))
    (norm_nonneg _)
  intro r hr
  let y := r^(n+1) • x
  have hy : π (e.exp y) = 1 :=
    (match_ker e d h.cont y).mpr (Submodule.smul_mem _ _ ((match_ker e d h.cont x).mp he))
  have hscale : e.exp y = D.δ r (e.exp x) := by
    rw [← D.linear_exp e hr,H.weight hx hr]
  have bd := hf.dist_le_mul (e.exp y) 1
  have hs := D.scale hr (e.exp x) 1
  rw [map_one] at hs
  rw [one,hscale,hs,mul_left_comm,← hscale] at bd
  have hh := (hB (F (e.exp y))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg bd _) B.coe_nonneg)
  rw [ha y hy,show y = r^(n+1) • x from rfl,map_smul,map_smul,norm_smul,
    Real.norm_of_nonneg (by positivity),mul_pow,mul_comm (r ^ (k+1)),← mul_assoc] at hh
  exact hh

end QINilpotent.PaperI.Geometry
