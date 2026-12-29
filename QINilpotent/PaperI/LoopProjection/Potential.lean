module

public import QINilpotent.PaperI.LoopDisplacement.Cost
public import QINilpotent.PaperI.LoopKappa.Theorem

/-! Deleting the time letter preserves the spatial equation, with the projected action. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {w : Bool → L} {P : G →* G} (π : Projection e w P)
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
    {A : Coefficients Ω U} {R : Potential S T}

namespace Projection
noncomputable def project (R : Potential S T) : Potential (action S P) T where
  P := pullSpatial R.P P
  strong := pullStrong R.strong π.cont
  x := R.x ∘ P
  f := R.f ∘ P
  k i := R.k i ∘ P
  M := R.M ∘ P
  first := R.first.comp π.cont
  second i := (R.second i).comp π.cont
  third := R.third.comp π.cont
  add g h := by simp only [Function.comp_apply,map_mul]; exact R.add _ _
  rebase i g h := by simp only [Function.comp_apply,map_mul]; exact R.rebase _ _ _

theorem row (R : Potential S T) (l : Dual ℝ U) :
    (π.project R).row l = R.row l ∘ P := by
  funext g
  apply Lp.ext
  exact ((π.project R).row_ae l g).trans (R.row_ae l (P g)).symm

theorem space_eq (h : Equations R e (w true) A) :
    Equations (π.project R) e (w true) A where
  velocity := h.velocity
  fixed := h.fixed
  linear := h.linear
  lower := h.lower
  error := h.error.comp π.cont
  interior j := (h.interior j).comp π.cont
  df l g := by
    simp only [project,Function.comp_apply,map_mul,π.space]
    exact h.df l (P g)
  dk j g := by
    simp only [project,Function.comp_apply,map_mul,π.space]
    exact h.dk j (P g)
  dM g := by
    change Rate μ (fun t => R.M (P (_ * _))) _ _
    simp only [map_mul,π.space]
    exact h.dM (P g)
  ordered j g := by
    change Rate μ (fun t => R.main j (P (_ * _))) _ _
    simp only [map_mul,π.space]
    exact h.ordered j (P g)
end Projection

end QINilpotent.PaperI.Loops
