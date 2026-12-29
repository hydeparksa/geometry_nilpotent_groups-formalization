module

public import QINilpotent.PaperI.WordLift.Parameter

/-! Horizontal words and endpoints of the lifted first paths. The most recent letter is at the head. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {f : G → V} (hf : LipschitzWith K f)

noncomputable def wordPoint : List V → G
  | [] => 1
  | v :: w => wordPoint w * H.horizontal.lift v

noncomputable def travel (f : G → V) : List V → G
  | [] => 1
  | v :: w => travel f w * arc H (f ∘ path H.horizontal (wordPoint H w) v) 1

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem words_onto : Function.Surjective (wordPoint H) := by
  intro x
  obtain ⟨_,h⟩ := (presentation H).reach x
  induction h with
  | start => exact ⟨[],rfl⟩
  | step _ v ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨v :: w,rfl⟩

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem word_scale {r : ℝ} (hr : 0 < r) (w : List V) :
    wordPoint H (w.map (fun v => r • v)) = D.δ r (wordPoint H w) := by
  induction w with
  | nil => simp [wordPoint]
  | cons v w ih =>
    rw [List.map_cons,wordPoint,wordPoint,ih,map_mul]
    exact congrArg (D.δ r (wordPoint H w) * ·) (H.scale hr v).symm

include hf in
theorem travel_first (w : List V) :
    H.horizontal.p (travel H f w) = f (wordPoint H w) - f 1 := by
  induction w with
  | nil => simp [wordPoint,travel,H.horizontal.one]
  | cons v w ih =>
    obtain ⟨_,hl⟩ := path_lip H.horizontal (wordPoint H w) v
    rw [travel,H.horizontal.add,ih,(arc_spec H (hf.comp hl)).2.2,wordPoint]
    simp only [Function.comp_apply,path,zero_smul,one_smul,Horizontal.lift,map_zero,e.zero,mul_one]
    abel

end QINilpotent.PaperI.Geometry
