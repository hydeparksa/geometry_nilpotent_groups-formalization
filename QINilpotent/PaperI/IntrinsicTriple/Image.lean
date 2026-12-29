module

public import QINilpotent.PaperI.IntrinsicTriple.Source

/-! The tensor on the ordinary first image is determined by the tensor on the stable space. -/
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

noncomputable def lift (E : Submodule ℝ U) (p : U →ₗ[ℝ] D) : Image E p →ₗ[ℝ] E :=
  ((onto E p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto_surj E p))).choose

theorem onto_lift (E : Submodule ℝ U) (p : U →ₗ[ℝ] D) (x : Image E p) :
    onto E p (lift E p x) = x :=
  LinearMap.congr_fun ((onto E p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto_surj E p))).choose_spec x

noncomputable def induced (t : Triple U Z) (E : Submodule ℝ U) (p : U →ₗ[ℝ] D) :=
  t.pull (E.subtype.comp (lift E p))

include read inv

theorem Reads.induced (x y z : E) :
    (Detection.induced t E p).T (onto E p x) (onto E p y) (onto E p z) = t.T x y z := by
  have he (v : E) : p (lift E p (onto E p v)).val = p v.val :=
    congrArg Subtype.val (onto_lift E p (onto E p v))
  exact read.congr p inv (he x) (he y) (he z)

theorem Reads.induced_zero :
    (Detection.induced t E p).T = 0 ↔ Vanishes t E E E := by
  constructor
  · intro hn x hx y hy z hz
    have hh := read.induced p inv ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
    rw [hn] at hh
    exact hh.symm
  · intro hn
    refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    exact hn _ (lift E p x).property _ (lift E p y).property _ (lift E p z).property

end QINilpotent.PaperI.Detection
