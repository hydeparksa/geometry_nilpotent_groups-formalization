module

public import QINilpotent.PaperI.WordBisection.Origins

/-! The lift of a first-coordinate cocycle obeys the group law at the cut. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {O : Origins μ G} {f : Ω → G → V}

structure FirstPaths (K : ℝ≥0) (O : Origins μ G) (f : Ω → G → V) : Prop where
  lip : ∀ ω, LipschitzWith K (f ω)
  based : ∀ ω, f ω 1 = 0
  meas : ∀ x, AEStronglyMeasurable (fun ω => f ω x) μ
  rule : ∀ x, ∀ᵐ ω ∂μ, ∀ y, f ω (x*y) = f ω x + f (O.move x ω) y

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem travel_add (v : V) (g : G → V) (w : List V) :
    travel H (fun x => v + g x) w = travel H g w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [travel,travel,ih]
    simp only [arc,Function.comp_apply,add_sub_add_left_eq_sub]

noncomputable def lifted (f : Ω → G → V) (w : List V) (ω : Ω) := travel H (f ω) w
noncomputable def firstPath (f : Ω → G → V) (w : List V) (ω : Ω) := f ω (wordPoint H w)

variable (F : FirstPaths K O f)
include F

theorem FirstPaths.product (w : List V) :
    ∀ᵐ ω ∂μ, lifted H f w ω = (cuts H O).before (lifted H f) w ω *
      (cuts H O).after (lifted H f) w ω := by
  let a := wordPoint H ((cuts H O).left w)
  filter_upwards [F.rule a] with ω h
  have he : (fun x => f ω (a*x)) = (fun x => f ω a + f (O.move a ω) x) := funext h
  have e := (cuts_spec H O w).lifted (F.lip ω)
  dsimp only [a] at he
  rw [he,travel_add] at e
  exact e

theorem FirstPaths.project (w : List V) (ω : Ω) :
    H.horizontal.p (lifted H f w ω) = firstPath H f w ω := by
  rw [lifted,travel_first H (F.lip ω),F.based,sub_zero]
  rfl

end QINilpotent.PaperI.Geometry
