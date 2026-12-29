module

public import QINilpotent.PaperII.Cofactor.Horizontal

/-! Paper II, red:center. At a point of invertible Pansu
differentiation the expansion is bounded below on a whole ball
when one endpoint is fixed at the centre. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Stratified

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G} {F : G → G} {x : G}

def lowerAt (F : G → G) (x : G) : Prop :=
  ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ y, dist y x < r → b * dist y x ≤ dist (F y) (F x)

variable [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem limitAt.lowerAt {A : G →* G} (h : limitAt D F x A) (hf : LocallyLipschitz F)
    (hi : Function.Injective A) : lowerAt F x := by
  have hc : IsCompact (sphere (1 : G) 1) :=
    (compact_ball_one D 1).of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  obtain ⟨a,ha,bd⟩ := hc.exists_forall_le'
    ((h.continuous hf).dist continuous_const).continuousOn
    (a := 0) (f := fun u => dist (A u) 1) (by
      intro u hu
      apply dist_pos.mpr
      intro eq
      have e := hi (eq.trans A.map_one.symm)
      simp [mem_sphere,e] at hu)
  have conv := tendstoLocallyUniformly_iff_forall_isCompact.mp (h.locally_uniform hf) _ hc
  obtain ⟨r,hr,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendstoUniformlyOn_iff.mp conv (a/2) (half_pos ha))
  refine ⟨a/2,r,half_pos ha,hr,fun y hy => ?_⟩
  by_cases he : y = x
  · simp [he]
  let t := dist y x
  have ht : 0 < t := dist_pos.mpr he
  let u := (D.δ t).symm (x⁻¹*y)
  have eu : x * D.δ t u = y := by simp [u]
  have hu : u ∈ sphere (1 : G) 1 := by
    apply mem_sphere.mpr
    apply mul_left_cancel₀ ht.ne'
    rw [← dist_zoom D x u ht,eu,mul_one]
  have le : a/2 ≤ dist (rescale D F x t u) 1 := by
    have d := l (show t ∈ Ioo 0 r from ⟨ht,hy⟩) u hu
    linarith [bd u hu,dist_triangle (A u) (rescale D F x t u) 1]
  have eq : F x * D.δ t (rescale D F x t u) = F y := by simp [rescale,eu]
  have d := dist_zoom D (F x) (rescale D F x t u) ht
  rw [eq] at d
  rw [d,mul_comm (a/2)]
  exact mul_le_mul_of_nonneg_left le ht.le

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L]

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem limitAt.injective_of_signed {A : G →* G} (h : limitAt D F x A) (ha : Continuous A)
    (hj : signed e D F x ≠ 0) : Function.Injective A := by
  intro u v huv
  apply e.exp.symm.injective
  apply ((pansu e D F x).toLinearMap.equivOfDetNeZero hj).injective
  change pansu e D F x (e.exp.symm u) = pansu e D F x (e.exp.symm v)
  simp only [h.pansu_eq ha,e.logHom_apply,e.exp.apply_symm_apply,huv]

theorem red_center (hf : LocallyLipschitz F) (h : pansuAt D F x) (hj : signed e D F x ≠ 0) :
    lowerAt F x := by
  obtain ⟨A,lim,ha⟩ := h
  exact lim.lowerAt hf (lim.injective_of_signed ha hj)

end QINilpotent.PaperII
