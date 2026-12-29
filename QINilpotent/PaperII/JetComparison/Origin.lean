module

public import QINilpotent.PaperII.JetComparison.Cauchy

/-! The value and first derivatives at unit width and at the identity
are smooth functions of the first jet. They obey a common Lipschitz
estimate with respect to the input. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

open Profile Mollifier

noncomputable def origin (F : G → G) :=
  (e.exp.symm (φ.mean H F 1 1),Weak.jacobian e (φ.mean H F 1) 1,φ.time H F 1 1)

noncomputable def unpack (e : ExpChart G L) (j : Tangent (ℝ × L) L) :=
  (j.1,spacePart e j,timePart e j)

theorem origin_eq (hf : Continuous F) :
    origin φ H F = unpack e (prolong (φ.centred H F) 0) := by
  rw [origin,unpack,φ.origin_space H hf,φ.origin_time H hf]
  simp only [prolong,Mollifier.centred,Prod.fst_zero,Prod.snd_zero,Real.exp_zero,e.zero]

theorem origin_hom (A : G →* G) (ha : Continuous A) :
    origin φ H A = (0,e.logHom e A ha,0) := by
  rw [origin,φ.mean_hom H A ha zero_lt_one,map_one,(φ.origin_hom H A ha).1,
    (φ.origin_hom H A ha).2,← e.zero,e.exp.symm_apply_apply]

theorem origin_compare {W U : Set G} (hw : φ.window D {0} W)
    (hc : IsCompact W) (hu : IsCompact U) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ F : G → G, Continuous F → MapsTo F W U →
      ‖origin φ H F‖ ≤ B ∧ ∀ Y : G → G, Continuous Y → MapsTo Y W U →
        dist (origin φ H F) (origin φ H Y) ≤
          C * ∫ y in W, dist (e.exp.symm (F y)) (e.exp.symm (Y y)) ∂μ := by
  obtain ⟨B,C,hB,hC,h⟩ :=
    φ.jet_estimates H (IsJet.next IsJet.base) hw hc isCompact_singleton hu
  have sm : ContDiff ℝ ∞ (unpack e) :=
    contDiff_fst.prodMk ((smooth_spacePart H).prodMk (smooth_timePart H))
  have cp := isCompact_closedBall (0 : Tangent (ℝ × L) L) B
  obtain ⟨M,hm⟩ := cp.exists_bound_of_continuousOn sm.continuous.continuousOn
  obtain ⟨J,hj⟩ := (sm.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact cp
  refine ⟨max M 0,(J : ℝ)*C,le_max_right _ _,by positivity,fun F hf mf => ?_⟩
  have b := h 0 rfl F hf mf
  rw [origin_eq φ H hf]
  have hb' := mem_closedBall_zero_iff.mpr b.1
  refine ⟨(hm _ hb').trans (le_max_left _ _),fun Y c m => ?_⟩
  rw [origin_eq φ H c,mul_assoc]
  exact (hj.dist_le_mul _ hb' _ (mem_closedBall_zero_iff.mpr (h 0 rfl Y c m).1)).trans
    (mul_le_mul_of_nonneg_left (b.2 Y c m) J.coe_nonneg)

end QINilpotent.PaperII.Energy
