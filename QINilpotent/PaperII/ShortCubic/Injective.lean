module

public import QINilpotent.PaperII.ShortCubic.Wedge

/-! A map on elementary wedges respecting the second bracket is equivariant. Its kernel is therefore either zero or the whole adjoint module. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set RankOne OrthogonalModel PeriodicModel
open scoped RealInnerProductSpace InnerProduct

namespace Vector
open RealLayers
variable {W E : Type*} [LieRing W] [LieAlgebra ℝ W] [LieRing E] [LieAlgebra ℝ E]
    {P : Pair ℝ E} {θ : P.P →ₗ[ℝ] W} {F : E →ₗ[ℝ] W}
    (gen : ∀ Z : Submodule ℝ E, (∀ a ∈ P.P, ∀ b ∈ P.P, ⁅a,b⁆ ∈ Z) → P.k ≤ Z)
    (h : Compatible θ) (m : ∀ x y : P.P, F ⁅x.val,y.val⁆ = ⁅θ x,θ y⁆)
include gen h m

theorem stable {a x : E} (g : a ∈ P.k) (l : x ∈ P.k) (v : F x = 0) : F ⁅a,x⁆ = 0 := by
  obtain ⟨D,u⟩ := h a g
  let Z := LinearMap.ker (F.comp (LieAlgebra.ad ℝ E a) - D.toLinearMap.comp F)
  have k : P.k ≤ Z := by
    apply gen
    intro b t c r
    change F ⁅a,⁅b,c⁆⁆ - D (F ⁅b,c⁆) = 0
    rw [leibniz_lie,map_add,m ⟨⁅a,b⁆,P.kp g t⟩ ⟨c,r⟩,m ⟨b,t⟩ ⟨⁅a,c⁆,P.kp g r⟩,
      m ⟨b,t⟩ ⟨c,r⟩,u ⟨b,t⟩,u ⟨c,r⟩,D.apply_lie_eq_add,add_comm,sub_self]
  have z : F ⁅a,x⁆ - D (F x) = 0 := k l
  rwa [v,map_zero,sub_zero] at z

theorem injective (s : SimpleEven P) (n : ∃ a b, ⁅θ a,θ b⁆ ≠ 0) :
    (F.comp P.k.subtype).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro x g
  by_contra v
  have z : P.k ⊓ LinearMap.ker F ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨x.val,⟨x.property,g⟩,fun e => v (Subtype.ext e)⟩
  have a := s _ inf_le_left
    (fun _ a _ b => ⟨P.kk a b.1,stable gen h m a b.1 b.2⟩) z
  obtain ⟨u,v,t⟩ := n
  exact t ((m u v).symm.trans (a (P.pp u.property v.property)).2)

end Vector

end QINilpotent.PaperII.Short
