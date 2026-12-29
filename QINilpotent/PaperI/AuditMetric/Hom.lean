module

public import QINilpotent.PaperI.AuditMetric.Bilipschitz

/-! A continuous homomorphism sends an exponential polygon to an exponential polygon. Its distortion is bounded by the norm of the induced linear map. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set
open Geometry PaperII.Weak Metric Filter Topology Scaling
open scoped ContDiff Pointwise NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}
variable {H M : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (d : ExpChart H M) (f : G →* H) (h : Continuous f)

theorem polygon_hom (w : Polygon e LinearMap.id x r) :
    length d (f x) ≤ ‖e.logHom d f h‖ * r := by
  induction w with
  | start => simp
  | @step g a wa v ih =>
    rw [LinearMap.id_apply,map_mul,mul_add]
    refine (length_mul d _ _).trans (add_le_add ih ((length_log d _).trans ?_))
    exact (e.logHom d f h).le_opNorm v

theorem length_hom (x : G) : length d (f x) ≤ (‖e.logHom d f h‖+1) * length e x := by
  rw [← div_le_iff₀' (by positivity),le_length]
  intro s w
  rw [div_le_iff₀' (by positivity)]
  exact (polygon_hom e d f h w).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) w.nonneg)

section
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {e : ExpChart G L} {d : ExpChart H M} {B C : ℝ}

theorem Comparison.hom (p : Comparison e B) (q : Comparison d C)
    (f : G →* H) (h : Continuous f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hb := zero_le_one.trans p.unit
  have hc := zero_le_one.trans q.unit
  refine ⟨(C * ((‖e.logHom d f h‖+1)*B)).toNNReal,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity),mul_assoc,mul_assoc]
  refine (q.upper _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← map_inv,← map_mul]
  exact (length_hom e d f h _).trans (mul_le_mul_of_nonneg_left (p.lower _ _) (by positivity))

theorem Comparison.bilipschitz (p : Comparison e B) (q : Comparison d C)
    (f : G ≃* H) (h : Continuous f) (k : Continuous f.symm) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ LipschitzWith K f ∧ AntilipschitzWith K f := by
  obtain ⟨R,l⟩ := p.hom q f.toMonoidHom h
  obtain ⟨S,u⟩ := q.hom p f.symm.toMonoidHom k
  refine ⟨max 1 (max R S),le_max_left _ _,l.weaken ((le_max_left _ _).trans (le_max_right _ _)),
    AntilipschitzWith.of_le_mul_dist fun x y => ?_⟩
  have hu := (u.weaken (show S ≤ max 1 (max R S) from
    (le_max_right _ _).trans (le_max_right _ _))).dist_le_mul (f x) (f y)
  simpa only [MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using hu

end

end QINilpotent.PaperI.Examples.Paths
