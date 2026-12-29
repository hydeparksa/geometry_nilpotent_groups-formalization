module

public import QINilpotent.PaperI.VariationLaw.Homogeneous

/-! Compactness on the normalised inputs gives uniform constants, including when the error parameter tends to zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Triple V Z)

theorem bound₂ {K : ℝ} (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε d : ℝ} {v p q : V}, ε ∈ Icc (0:ℝ) 1 → 0 ≤ d →
      ‖v‖ ≤ K*d → ‖p‖ ≤ K*d → ‖q‖ ≤ K*d → ‖defect₂ R ε v p q‖ ≤ B*d^2 := by
  let F := fun x : ℝ × V × V × V => defect₂ R x.1 x.2.1 x.2.2.1 x.2.2.2
  have ct : Continuous F := continuous₂ R (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have a := isCompact_closedBall (0:V) K
  obtain ⟨C,h⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (a.prod (a.prod a))).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨max C 1,by positivity,?_⟩
  intro ε d v p q he hd hv hp hq
  obtain ⟨v,mv,rfl⟩ := factor_norm hd hk hv
  obtain ⟨p,mp,rfl⟩ := factor_norm hd hk hp
  obtain ⟨q,mq,rfl⟩ := factor_norm hd hk hq
  rw [scale₂,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right ((h (ε,v,p,q) ⟨he,mv,mp,mq⟩).trans
    (le_max_left _ _)) (sq_nonneg _)

theorem bound₃ [FiniteDimensional ℝ Z] {K M : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε d : ℝ} {v p q : V} {w y : V →L[ℝ] Z}, ε ∈ Icc (0:ℝ) 1 →
      0 ≤ d → ‖v‖ ≤ K*d → ‖p‖ ≤ K*d → ‖q‖ ≤ K*d → ‖w‖ ≤ M*d^2 → ‖y‖ ≤ M*d^2 →
      ‖defect₃ R ε v p q w y‖ ≤ B*d^3 := by
  let F := fun x : ℝ × V × V × V × (V →L[ℝ] Z) × (V →L[ℝ] Z) =>
    defect₃ R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  have ct : Continuous F := continuous₃ R (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have a := isCompact_closedBall (0:V) K
  have b := isCompact_closedBall (0:V →L[ℝ] Z) M
  obtain ⟨C,h⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (a.prod (a.prod (a.prod (b.prod b))))).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨max C 1,by positivity,?_⟩
  intro ε d v p q w y he hd hv hp hq hw hy
  obtain ⟨v,mv,rfl⟩ := factor_norm hd hk hv
  obtain ⟨p,mp,rfl⟩ := factor_norm hd hk hp
  obtain ⟨q,mq,rfl⟩ := factor_norm hd hk hq
  obtain ⟨w,mw,rfl⟩ := factor_norm (sq_nonneg _) hm hw
  obtain ⟨y,my,rfl⟩ := factor_norm (sq_nonneg _) hm hy
  rw [scale₃,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right ((h (ε,v,p,q,w,y) ⟨he,mv,mp,mq,mw,my⟩).trans
    (le_max_left _ _)) (by positivity)

end QINilpotent.PaperI.Geometry.Variation
