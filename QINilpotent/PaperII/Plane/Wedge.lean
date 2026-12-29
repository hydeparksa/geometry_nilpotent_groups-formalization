module

public import QINilpotent.PaperII.Plane.Closed

/-! Identify the two-coordinate calculation with the
weak exterior derivative against every constant frame. -/
@[expose] public section
namespace QINilpotent.PaperII.Plane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Hankel

variable {h a : ℂ → ℂ} {s : Set ℂ} {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
variable {U W : ℂ → ℂ →L[ℝ] ℝ}

noncomputable def flag (s : Set ℂ) := s.indicator (fun _ => (1 : ℝ))

theorem wedge_eq {α : Form ℂ 1} {A : ℂ →L[ℝ] ℝ} {r : ℝ}
    (b : ∀ v, α v = r * A (v 0)) (L : ℂ →L[ℝ] ℝ) (v : Fin 2 → ℂ) :
    wedge L α v = ((v 0).im * (v 1).re - (v 0).re * (v 1).im) * (r * L (turn A)) := by
  rw [wedge_apply,Fin.sum_univ_two,b,b]
  change (-1 : ℤ)^0 • (L (v 0) * (r * A (v 1))) +
    (-1 : ℤ)^1 • (L (v 1) * (r * A (v 0))) = _
  rw [eval L (v 0),eval L (v 1),eval A (v 0),eval A (v 1),turn,map_add,map_smul,map_smul]
  simp only [pow_zero,pow_one,one_smul,neg_smul,smul_eq_mul]
  ring

theorem Closed.weak {F : ℂ → Form ℂ 1} (h : Closed s U) (m : MeasurableSet s)
    (b : ∀ᵐ x, ∀ v, F x v = flag s x * U x (v 0)) :
    Leaf.weakClosed volume F := by
  intro χ c p v
  have t := (h χ c p).2
  rw [← integral_indicator m] at t
  let d := (v 0).im * (v 1).re - (v 0).re * (v 1).im
  refine Eq.trans (integral_congr_ae (g := fun x => d * s.indicator
    (fun z => fderiv ℝ χ z (turn (U z))) x) ?_) ?_
  · filter_upwards [b] with x a
    rw [wedge_eq a]
    by_cases q : x ∈ s <;> simp [flag,d,q]
  rw [integral_const_mul,t,mul_zero]

end QINilpotent.PaperII.Plane
