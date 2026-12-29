module

public import QINilpotent.PaperII.ShortCubic.Injective

/-! A surviving second bracket identifies the full adjoint module with its image. A linear left inverse then transfers every alternating form. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set RankOne OrthogonalModel PeriodicModel
open scoped RealInnerProductSpace InnerProduct

namespace Vector

open RealLayers
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I W : Type*} [DecidableEq I] [Fintype I] [LieRing W] [LieAlgebra ℝ W]
    {s : Signs ℝ I} {j : I} (d : 3 ≤ Fintype.card I)
    {θ : (s.vector d).P →ₗ[ℝ] W}

theorem lift (p : Lorentz s j) (h : Compatible θ) (n : ∃ a b, ⁅θ a,θ b⁆ ≠ 0)
    (B : (s.vector d).P →ₗ[ℝ] (s.vector d).P →ₗ[ℝ] ℝ)
    (skew : ∀ a b, B b a = -B a b) :
    ∃ l : Dual ℝ W, ∀ a b, l ⁅θ a,θ b⁆ = B a b := by
  let A := (LieAlgebra.ad ℝ W).toLinearMap.compl₁₂ θ θ
  obtain ⟨F,m⟩ := factor s d A (fun x y => (lie_skew (θ y) (θ x)).symm)
  have g : ∀ x y, F ⁅x.val,y.val⁆ = ⁅θ x,θ y⁆ := m
  have v := injective s.block_brackets h g (p.vector d) n
  obtain ⟨Q,w⟩ := LinearMap.exists_leftInverse_of_injective _ v
  obtain ⟨J,t⟩ := factor s d B skew
  refine ⟨J.comp ((s.vector d).k.subtype.comp Q), fun a b => ?_⟩
  let u : (s.vector d).k := ⟨⁅a.val,b.val⁆,(s.vector d).pp a.property b.property⟩
  have e : Q (F ⁅a.val,b.val⁆) = u := LinearMap.congr_fun w u
  rw [← g,LinearMap.comp_apply,LinearMap.comp_apply,e]
  exact t a b

end Vector

end QINilpotent.PaperII.Short
