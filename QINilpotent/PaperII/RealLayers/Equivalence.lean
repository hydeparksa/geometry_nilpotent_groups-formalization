module

public import QINilpotent.PaperII.RealLayers.Full

/-! The induced real linear equivalences on all surviving layers, with their matrix brackets and the prescribed value on the generators. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open OrthogonalModel PeriodicModel

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}
namespace Comparison
variable (h : Comparison θ) (q : words θ.range n ≠ ⊥)

noncomputable def image : D.part ((n:ℤ)+1) →ₗ[ℝ] words θ.range n :=
  let v (x : D.part ((n:ℤ)+1)) := (h.exists_image q x.property).choose
  let g (x : D.part ((n:ℤ)+1)) : (x.val,v x) ∈ joint θ n := (h.exists_image q x.property).choose_spec
  { toFun := fun x => ⟨v x,second (g x)⟩
    map_add' := fun x y => Subtype.ext (h.respects.unique (g (x+y)) ((joint θ n).add_mem (g x) (g y)))
    map_smul' := fun a x => Subtype.ext (h.respects.unique (g (a • x)) ((joint θ n).smul_mem a (g x))) }

theorem graph (x : D.part ((n:ℤ)+1)) : (x.val,(h.image q x).val) ∈ joint θ n :=
  (h.exists_image q x.property).choose_spec

theorem bijective : Function.Bijective (h.image q) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    have g := h.graph q x
    rw [e] at g
    exact Subtype.ext (h.kernel q g)
  intro u
  obtain ⟨x,p⟩ := second_lift u.property
  exact ⟨⟨x,first p⟩,Subtype.ext (h.respects.unique (h.graph q _) p)⟩

noncomputable def equiv : D.part ((n:ℤ)+1) ≃ₗ[ℝ] words θ.range n :=
  LinearEquiv.ofBijective (h.image q) (h.bijective q)

theorem applies (x : D.part ((n:ℤ)+1)) : (x.val,(h.equiv q x).val) ∈ joint θ n :=
  h.graph q x

theorem generator (q : words θ.range 0 ≠ ⊥) (x : D.P) :
    (h.equiv q ⟨x.val,by simp [x.property]⟩).val = θ x :=
  h.respects.unique (h.applies q _) (joint_zero θ x)

theorem brackets (r : words θ.range m ≠ ⊥) (p : words θ.range (n+m+1) ≠ ⊥)
    (x : D.part ((n:ℤ)+1)) (y : D.part ((m:ℤ)+1)) :
    (h.equiv p ⟨⁅x.val,y.val⁆,by
      push_cast
      rw [show (n:ℤ)+m+1+1 = (n+1)+(m+1) by ring]
      exact D.part_lie x.property y.property⟩).val =
        ⁅(h.equiv q x).val,(h.equiv r y).val⁆ :=
  h.respects.unique (h.applies p _) (joint_bracket (h.applies q x) (h.applies r y))

end Comparison

end QINilpotent.PaperII.RealLayers
