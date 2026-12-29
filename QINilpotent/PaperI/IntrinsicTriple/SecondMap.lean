module

public import QINilpotent.PaperI.IntrinsicTriple.Image

/-! A single linear second coordinate extends both the ordinary projection and the evaluation of the descended tensor. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {m : U →ₗ[ℝ] W →ₗ[ℝ] Z} {E K : Submodule ℝ U}
    (read : Reads t β m E) (h : StableBracket F β K)
variable {D : Type*} [AddCommGroup D] [Module ℝ D] (p : U →ₗ[ℝ] D)
    (inv : map₂ β E (LinearMap.ker p ⊓ E) = ⊥)
variable {D' : Type*} [AddCommGroup D'] [Module ℝ D']
    (π₂ : W →ₗ[ℝ] D') (γ : D →ₗ[ℝ] D →ₗ[ℝ] D')

noncomputable def secondEvaluation (E : Submodule ℝ U) (p : U →ₗ[ℝ] D)
    (m : U →ₗ[ℝ] W →ₗ[ℝ] Z) : W →ₗ[ℝ] Image E p →ₗ[ℝ] Z :=
  m.flip.compl₂ (E.subtype.comp (lift E p))

noncomputable def secondPair (t : Triple U Z) (γ : U →ₗ[ℝ] U →ₗ[ℝ] D') :
    U →ₗ[ℝ] U →ₗ[ℝ] D' × (U →ₗ[ℝ] Z) :=
  LinearMap.mk₂ ℝ (fun x y => (γ x y, (t.T.flip x).flip y))
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)

include read inv

theorem Reads.evaluate (x y : E) (u : Image E p) :
    secondEvaluation E p m (β x y) u = (Detection.induced t E p).T u (onto E p x) (onto E p y) := by
  have he := read.induced p inv (lift E p u) x y
  rw [onto_lift] at he
  exact ((read _ (lift E p u).property x y).symm.trans he.symm)

end QINilpotent.PaperI.Detection
