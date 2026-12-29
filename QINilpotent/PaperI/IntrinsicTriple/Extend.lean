module

public import QINilpotent.PaperI.IntrinsicTriple.SecondMap

/-! The two linear components agree simultaneously on the bracket image of the stable subspace. -/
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

noncomputable def ordinaryPair (E : Submodule ℝ U) (p : U →ₗ[ℝ] D)
    (γ : D →ₗ[ℝ] D →ₗ[ℝ] D') :=
  (γ.comp (Image E p).subtype).compl₂ (Image E p).subtype

noncomputable def projectPair (E : Submodule ℝ U) (p : U →ₗ[ℝ] D)
    (m : U →ₗ[ℝ] W →ₗ[ℝ] Z) (π₂ : W →ₗ[ℝ] D') :=
  π₂.prod (secondEvaluation E p m)

include read inv

theorem Reads.projectPair (compat : ∀ x y, π₂ (β x y) = γ (p x) (p y)) (x y : E) :
    Detection.projectPair E p m π₂ (β x y) =
      secondPair (Detection.induced t E p) (ordinaryPair E p γ) (onto E p x) (onto E p y) :=
  Prod.ext (compat x y) (LinearMap.ext fun u => read.evaluate p inv x y u)

theorem Reads.range (compat : ∀ x y, π₂ (β x y) = γ (p x) (p y)) :
    (map₂ β E E).map (Detection.projectPair E p m π₂) =
      map₂ (secondPair (Detection.induced t E p) (ordinaryPair E p γ)) ⊤ ⊤ := by
  apply le_antisymm
  · rw [map_le_iff_le_comap,map₂_le]
    intro x hx y hy
    rw [mem_comap,read.projectPair p inv π₂ γ compat ⟨x,hx⟩ ⟨y,hy⟩]
    exact apply_mem_map₂ _ mem_top mem_top
  · refine map₂_le.mpr fun x _ y _ => ?_
    obtain ⟨a,rfl⟩ := onto_surj E p x
    obtain ⟨b,rfl⟩ := onto_surj E p y
    exact ⟨_,apply_mem_map₂ β a.property b.property,read.projectPair p inv π₂ γ compat a b⟩

end QINilpotent.PaperI.Detection
