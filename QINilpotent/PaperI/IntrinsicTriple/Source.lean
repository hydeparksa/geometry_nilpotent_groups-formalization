module

public import QINilpotent.PaperI.IntrinsicTriple.SecondStage

/-! Descent to the first image kills the projection kernel in each of the three slots. -/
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

abbrev Image (E : Submodule ℝ U) (p : U →ₗ[ℝ] D) := (p.comp E.subtype).range

noncomputable def onto (E : Submodule ℝ U) (p : U →ₗ[ℝ] D) : E →ₗ[ℝ] Image E p :=
  (p.comp E.subtype).rangeRestrict

theorem onto_surj (E : Submodule ℝ U) (p : U →ₗ[ℝ] D) :
    Function.Surjective (onto E p) := LinearMap.surjective_rangeRestrict _

include read inv

theorem Reads.common : LinearMap.ker (p.comp E.subtype) ≤ (t.pull E.subtype).common := by
  intro z hz
  apply (t.pull E.subtype).mem_common.mpr
  intro x y
  have he := apply_mem_map₂ β y.property (show z.val ∈ LinearMap.ker p ⊓ E from
    ⟨hz,z.property⟩)
  rw [inv,mem_bot] at he
  change t.T x.val y.val z.val = 0
  rw [read _ x.property,he,map_zero]

theorem Reads.congr {x y z a b c : E}
    (hx : p x = p a) (hy : p y = p b) (hz : p z = p c) :
    t.T x y z = t.T a b c := by
  have h {u v : E} (he : p u = p v) : u - v ∈ (t.pull E.subtype).common := by
    refine read.common p inv (LinearMap.mem_ker.mpr ?_)
    rw [map_sub]
    exact sub_eq_zero.mpr he
  exact (t.pull E.subtype).congr_mod_common (h hx) (h hy) (h hz)

end QINilpotent.PaperI.Detection
