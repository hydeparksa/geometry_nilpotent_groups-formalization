module

public import QINilpotent.PaperI.ExampleLaw.System

/-! Left translations preserve the differential in left frames, as well as the metric constants. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal


variable {u : H → H} {B : H → FrameMap} {K : ℝ}

theorem Frame.translate (h : Frame u B) (a b : H) :
    Frame (fun x => a * u (b*x)) (fun x => B (b*x)) :=
  ⟨(Smooth.left a).comp (h.smooth.comp (Smooth.left b)),h.field.comp (Smooth.left b),
    fun d => translate_speed (h.speed (translate_speed d b)) a⟩

theorem translate_bi (h : Bi e u K) (a b : H) : Bi e (fun x => a * u (b*x)) K := by
  refine ⟨h.unit,fun x y => ?_,fun x y => ?_,fun y => ?_⟩
  · simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h.upper (b*x) (b*y)
  · simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h.lower (b*x) (b*y)
  obtain ⟨x,hx⟩ := h.surj (a⁻¹*y)
  exact ⟨b⁻¹*x,by rw [mul_inv_cancel_left,hx,mul_inv_cancel_left]⟩

theorem Field.left_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : H → E} (h : Field f) (b : H) :
    D (fun x => f (b*x)) = fun x => D f (b*x) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ((h.comp (Smooth.left b)).deriv x v).unique
  simpa only [Function.comp_def,mul_assoc] using h.deriv (b*x) v

theorem Jets.translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : H → E} {n : ℕ} (h : Field f) (j : Jets n K f) (b : H) :
    Jets n K (fun x => f (b*x)) := by
  induction n generalizing E with
  | zero => exact fun x => j _
  | succ n ih =>
    rw [Jets.succ,h.left_D]
    exact ⟨fun x => j.value _,ih h.diff j.2⟩


end QINilpotent.PaperI.Examples.Heis
