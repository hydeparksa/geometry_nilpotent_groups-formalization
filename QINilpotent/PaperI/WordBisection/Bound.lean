module

public import QINilpotent.PaperI.WordBisection.Shift

/-! The lifted endpoint is controlled by the total length, independently of the piece count. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]

variable {C : ℝ≥0} (b : ∀ v, dist 1 (H.horizontal.lift v) ≤ C * ‖v‖)

include b in
omit [FiniteDimensional ℝ V] in
theorem letter_lip (x : G) (v : V) :
    LipschitzWith (C * ‖v‖₊) (path H.horizontal x v) := by
  have h := (isometry_mul_left x).lipschitzWith.comp
    ((H.horizontal.lines ⊤).lip ⟨v,Submodule.mem_top⟩)
  rw [one_mul] at h
  apply h.weaken
  change nnDist 1 (H.horizontal.lift ((1:ℝ) • v)) ≤ _
  rw [one_smul]
  exact NNReal.coe_le_coe.mp (b v)

include b in
omit [FiniteDimensional ℝ V] in
theorem word_bound (w : List V) : dist 1 (wordPoint H w) ≤ C * wordCost w := by
  induction w with
  | nil => simp [wordPoint,wordCost]
  | cons v w ih =>
    rw [wordPoint,wordCost,mul_add]
    refine (dist_triangle _ (wordPoint H w) _).trans (add_le_add ih ?_)
    simpa only [dist_mul_left,mul_one] using
      (show dist (wordPoint H w * 1) (wordPoint H w * H.horizontal.lift v) ≤ _ from
        by rw [dist_mul_left]; exact b v)

include b in
theorem travel_bound {f : G → V} (hf : LipschitzWith K f) (w : List V) :
    dist 1 (travel H f w) ≤ (C * (K * (C : ℝ))) * wordCost w := by
  induction w with
  | nil => simp [travel,wordCost]
  | cons v w ih =>
    rw [travel,wordCost,mul_add]
    refine (dist_triangle _ (travel H f w) _).trans (add_le_add ih ?_)
    have hl := hf.comp (letter_lip H b (wordPoint H w) v)
    have h := (arc_bound H hl b).dist_le_mul 0 1
    rw [(arc_spec H hl).1] at h
    rw [← dist_mul_left (travel H f w) 1 _,mul_one] at h
    simpa only [dist_zero_left,norm_one,NNReal.coe_mul,coe_nnNorm,mul_one,mul_assoc] using h

end QINilpotent.PaperI.Geometry
