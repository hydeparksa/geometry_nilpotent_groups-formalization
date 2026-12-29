module

public import QINilpotent.PaperI.NetBases.Regular

/-! Rebasing subtracts the old value at the new origin. This operation is controlled simultaneously in the base and the argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω A T Y : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (P : CentralFiltration a n)
    {p : Ω → A → Y} [FiniteDimensional ℝ Y]
    {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {u : G →* A} (hu : Continuous u) (π : Y →ₗ[ℝ] V)

def moved (p : Ω → A → Y) (u : G →* A) (ω : Ω) (b : A) (x : G) :=
  p ω (b * u x) - p ω b

def movedFirst (p : Ω → A → Y) (u : G →* A) (π : Y →ₗ[ℝ] V) (ω : Ω) (b : A) (x : G) :=
  π (moved p u ω b x)

theorem Controlled.sub {E : Type*} [NormedAddCommGroup E] {f g : Ω → E → Y}
    (a : Controlled f) (b : Controlled g) :
    Controlled (fun ω x => f ω x - g ω x) :=
  (controlled_linear (LinearMap.fst ℝ Y Y - LinearMap.snd ℝ Y Y)).comp (a.pair b)

include P hu

theorem UniformFirst.moved_control (h : UniformFirst a p) :
    Controlled (fun ω (z : T × L) => moved p u ω (a.exp z.1) (e.exp z.2)) := by
  let f := (e.logHom a u hu).toLinearMap
  have t := ((controlled_product (Ω := Ω) P).comp ((controlled_linear (LinearMap.fst ℝ T L)).pair
    (controlled_linear (f.comp (LinearMap.snd ℝ T L)))))
  have b := h.control P
  have g := (b.comp t).sub (b.comp (controlled_linear (LinearMap.fst ℝ T L)))
  have ee (x : L) : a.exp (f x) = u (e.exp x) := e.exp_logHom a u hu x
  simpa only [moved,ExpChart.product,a.exp.apply_symm_apply,LinearMap.comp_apply,
    LinearMap.fst_apply,LinearMap.snd_apply,ee] using g

theorem UniformFirst.first_control (h : UniformFirst a p) :
    Controlled (fun ω (z : T × L) => movedFirst p u π ω (a.exp z.1) (e.exp z.2)) :=
  (controlled_linear π).comp (h.moved_control P hu (e := e))

end QINilpotent.PaperI.Geometry
