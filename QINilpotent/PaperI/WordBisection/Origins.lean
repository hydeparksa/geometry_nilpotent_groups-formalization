module

public import QINilpotent.PaperI.WordBisection.Cut

/-! Moving the base to the midpoint of the word. -/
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

structure Origins (μ : Measure Ω) (G : Type*) where
  move : G → Ω → Ω
  mp : ∀ x, MeasurePreserving (move x) μ μ

noncomputable def front (w : List V) := (divide_half H w).choose
noncomputable def back (w : List V) := (divide_half H w).choose_spec.choose

variable (O : Origins μ G)

noncomputable def cuts : Bisection μ (List V) where
  size := wordCost
  nonneg := cost_nonneg
  left := front H
  right := back H
  first w := (divide_half H w).choose_spec.choose_spec.2.1.le
  second w := (divide_half H w).choose_spec.choose_spec.2.2.le
  shift w := O.move (wordPoint H (front H w))
  mp _ := O.mp _

theorem cuts_spec (w : List V) :
    Division H w ((cuts H O).left w) ((cuts H O).right w) :=
  (divide_half H w).choose_spec.choose_spec.1

noncomputable def atWord {A : Type*} (x : G → Ω → A) (w : List V) := x (wordPoint H w)

theorem cuts_law {A : Type*} {R : A → A → A → Prop} {x : G → Ω → A}
    (law : ∀ a b, ∀ᵐ ω ∂μ, R (x a ω) (x b (O.move a ω)) (x (a*b) ω)) (w : List V) :
    ∀ᵐ ω ∂μ, R ((cuts H O).before (atWord H x) w ω) ((cuts H O).after (atWord H x) w ω)
      (atWord H x w ω) := by
  unfold atWord
  rw [(cuts_spec H O w).point]
  exact law _ _

end QINilpotent.PaperI.Geometry
