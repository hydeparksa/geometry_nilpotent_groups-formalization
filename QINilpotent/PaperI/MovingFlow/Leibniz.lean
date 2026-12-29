module

public import QINilpotent.PaperI.MovingFlow.Derivative
public import QINilpotent.PaperI.MovingJordan.Theorem

/-! Preserving a bilinear law and satisfying its Leibniz rule pass to one another by the logarithm and exponential. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Newton
open Module Set
open Algebra Polynomial

open PaperII.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Module.End ℝ E} {m : ℕ}

variable (β : E →L[ℝ] E →L[ℝ] E)

noncomputable def bilinear : Jordan.Bilin E :=
  (ContinuousLinearMap.coeLM ℝ).comp β.toLinearMap

def Leibniz (D : Module.End ℝ E) :=
  ∀ x y, D (β x y) = β (D x) y + β x (D y)

theorem log_leibniz (hn : N^m = 0)
    (h : ∀ x y, β ((1+N) x) ((1+N) y) = (1+N) (β x y)) :
    Leibniz β (logarithm N m) := by
  intro x y
  have eq (t : ℝ) : β (path N m t x) (path N m t y) = path N m t (β x y) :=
    path_law hn (bilinear β) h x y t
  have d := (β.hasFDerivAt.comp_hasDerivAt 0 (path_deriv_zero N m x)).clm_apply
    (path_deriv_zero N m y)
  simp only [Function.comp_apply,eq,path_zero hn,one_apply_eq_self] at d
  exact (path_deriv_zero N m (β x y)).unique d

variable [FiniteDimensional ℝ E]

noncomputable def timeOne (D : Module.End ℝ E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinearMap (flow (LinearMap.toContinuousLinearMap D) 1).toLinearMap
    (flow (LinearMap.toContinuousLinearMap D) (-1)).toLinearMap
    (LinearMap.ext (flow_inverse _ 1)) (LinearMap.ext fun x => by
      have h := flow_inverse (LinearMap.toContinuousLinearMap D) (-1) x
      rw [neg_neg] at h
      exact h)

theorem timeOne_law {D : Module.End ℝ E} (h : Leibniz β D) (x y : E) :
    timeOne D (β x y) = β (timeOne D x) (timeOne D y) := by
  let A := LinearMap.toContinuousLinearMap D
  have d (t : ℝ) : HasDerivAt (fun s => β (flow A s x) (flow A s y))
      (A (β (flow A t x) (flow A t y))) t := by
    change HasDerivAt _ (D _) _
    rw [h]
    exact (β.hasFDerivAt.comp_hasDerivAt t (flow_vector A t x)).clm_apply (flow_vector A t y)
  have he := flow_solution A _ d 1
  rw [flow_zero] at he
  exact he

end QINilpotent.PaperI.Moving.Newton
