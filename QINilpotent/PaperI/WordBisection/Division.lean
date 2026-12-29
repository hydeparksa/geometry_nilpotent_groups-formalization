module

public import QINilpotent.PaperI.WordBisection.Segment

/-! Splitting a word gives the same split both before and after lifting. -/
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

noncomputable def wordCost : List V → ℝ
  | [] => 0
  | v :: w => wordCost w + ‖v‖

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem cost_nonneg (w : List V) : 0 ≤ wordCost w := by
  induction w with
  | nil => exact le_rfl
  | cons v w ih => exact add_nonneg ih (norm_nonneg v)

structure Division (w a b : List V) : Prop where
  point : wordPoint H w = wordPoint H a * wordPoint H b
  lifted : ∀ {K : ℝ≥0} {f : G → V}, LipschitzWith K f →
    travel H f w = travel H f a * travel H (fun x => f (wordPoint H a * x)) b

variable {H} {w a b : List V}

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem Division.extend (h : Division H w a b) (v : V) :
    Division H (v :: w) a (v :: b) := by
  refine ⟨by rw [wordPoint,h.point,wordPoint,mul_assoc],?_⟩
  intro K f hf
  rw [travel,h.lifted hf,travel,mul_assoc,h.point]
  simp only [Function.comp_def,path,mul_assoc]

theorem divide_letter (H : Stratified e D i c) (w : List V) (v : V) (r : ℝ) :
    Division H (v :: w) ((r • v) :: w) [(1-r) • v] := by
  constructor
  · simp only [wordPoint,one_mul,mul_assoc]
    exact congrArg (wordPoint H w * ·) (letter_split H v r)
  · intro K f hf
    rw [travel,travel,travel,travel,wordPoint,wordPoint,one_mul,mul_assoc]
    exact congrArg (travel H f w * ·) (arc_split H hf _ v r)

end QINilpotent.PaperI.Geometry
