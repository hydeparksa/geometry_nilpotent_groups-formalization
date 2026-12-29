module

public import QINilpotent.PaperI.VariationWords.Increment

/-! Eventual uniform controls on each fixed compact interval are inherited from the estimates on balls. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable (m : Motion U l B u) [IsIsometricSMul G G]

omit [FiniteDimensional ℝ V] in
theorem controls (w : List V) (v : V) {S : Set ℝ} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in (l : Filter ℕ),
      Control S K (m.ε n) (m.A n v) (m.first n w v) := by
  let p := path H.horizontal (wordPoint H w) v
  obtain ⟨J,hJ⟩ : ∃ J, LipschitzWith J p := path_lip _ _ _
  have hc : Continuous (fun t => dist 1 (p t)) := continuous_const.dist hJ.continuous
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  have inside {t : ℝ} (ht : t ∈ S) : dist 1 (p t) ≤ R :=
    (le_abs_self _).trans (hR t ht)
  obtain ⟨C,hC,hh⟩ := m.holder R
  let M := ‖B v‖ + 1
  let K := max M (C * (J:ℝ)^(2/3:ℝ))
  have hm : ‖B v‖ < M := by unfold M; linarith
  refine ⟨K,(norm_nonneg _).trans (hm.le.trans (le_max_left _ _)),?_⟩
  filter_upwards [hh,m.small.eventually (gt_mem_nhds zero_lt_one),
    (m.columns v).norm.eventually (gt_mem_nhds hm)] with n hold he hv
  refine ⟨(norm_nonneg _).trans (hm.le.trans (le_max_left _ _)),m.pos n,le_of_lt he,
    (le_of_lt hv).trans (le_max_left _ _),?_⟩
  intro s t st
  rw [← dist_eq_norm_sub,dist_comm]
  refine (hold (inside st.left) (inside st.right)).trans ?_
  have eq := Real.rpow_le_rpow dist_nonneg (hJ.dist_le_mul s t) (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.mul_rpow (by positivity) dist_nonneg] at eq
  refine (mul_le_mul_of_nonneg_left eq hC.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_nonneg s t)

end Motion

end QINilpotent.PaperI.Geometry.Variation
