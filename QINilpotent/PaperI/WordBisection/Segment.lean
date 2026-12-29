module

public import QINilpotent.PaperI.PathStable.Compare

/-! Cutting one horizontal letter preserves the lifted path. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem letter_split (v : V) (r : ℝ) :
    H.horizontal.lift v = H.horizontal.lift (r • v) * H.horizontal.lift ((1-r) • v) := by
  simp only [Horizontal.lift,map_smul,← e.line,add_sub_cancel,one_smul]

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem letter_move (x : G) (v : V) (r s t : ℝ) :
    x * H.horizontal.lift (r • v) * H.horizontal.lift (t • (s • v)) =
      path H.horizontal x v (r + s*t) := by
  simp only [path,Horizontal.lift,map_smul,smul_smul,mul_assoc,← e.line,mul_comm t s]

theorem arc_split {f : G → V} (hf : LipschitzWith K f) (x : G) (v : V) (r : ℝ) :
    arc H (f ∘ path H.horizontal x v) 1 =
      arc H (f ∘ path H.horizontal x (r • v)) 1 *
      arc H ((fun z => f (x * H.horizontal.lift (r • v) * z)) ∘
        path H.horizontal 1 ((1-r) • v)) 1 := by
  let u := f ∘ path H.horizontal x v
  obtain ⟨_,hl⟩ := path_lip H.horizontal x v
  have hu := hf.comp hl
  have he : f ∘ path H.horizontal x (r • v) = (fun t => u (r*t)) := by
    funext t
    simp only [u,Function.comp_apply,path,smul_smul,mul_comm t r]
  have hs : (fun z => f (x * H.horizontal.lift (r • v) * z)) ∘
      path H.horizontal 1 ((1-r) • v) = u ∘ (fun t => r + (1-r)*t) := by
    funext t
    simp only [u,Function.comp_apply,path,one_mul]
    exact congrArg f (letter_move H x v r (1-r) t)
  have hL : LipschitzWith ‖1-r‖₊ (fun t => r + (1-r)*t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_add_left,dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,coe_nnNorm]
  rw [he,hs,arc_speed H hu,arc_change H hu hL]
  simp only [mul_zero,mul_one,add_zero,add_sub_cancel,mul_inv_cancel_left]

end QINilpotent.PaperI.Geometry
