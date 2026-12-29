module

public import QINilpotent.PaperII.LightTrace.Vector
public import QINilpotent.PaperII.LightTrace.Quartic

/-! Extend a change of transverse coordinates by fixing the two null rays. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)
variable {J : Type*} [Fintype J] (b₀ : OrthonormalBasis J ℝ U) (g : Module.End ℝ U)

omit [DecidableEq I] in
theorem tensor_action (s : Signs ℝ I) (a b c : I → ℝ) :
    s.tensor a b *ᵥ c = s.form b c • a := by
  rw [Signs.tensor,Matrix.vecMulVec_mulVec]
  funext j
  simp [Signs.form,mul_comm]

noncomputable def extend :=
  1 + ∑ j, s.tensor (p.E ((g - 1) (b₀ j))) (p.E (b₀ j))

theorem extend_ray (r : ℝ) : p.extend b₀ g *ᵥ ray t i r = ray t i r := by
  rw [extend,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.sum_mulVec]
  simp only [tensor_action,p.perp',zero_smul,Finset.sum_const_zero,add_zero]

theorem extend_space (u : U) : p.extend b₀ g *ᵥ p.E u = p.E (g u) := by
  rw [extend,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.sum_mulVec]
  simp only [tensor_action,p.product,← map_smul]
  rw [← map_sum,← map_sum,b₀.sum_repr',LinearMap.sub_apply,one_apply_eq_self,
    map_sub,add_sub_cancel]

theorem extend_form (h : ∀ u v, ⟪g u,g v⟫ = ⟪u,v⟫) (a b : I → ℝ) :
    s.form (p.extend b₀ g *ᵥ a) (p.extend b₀ g *ᵥ b) = s.form a b := by
  obtain ⟨x,y,u,rfl⟩ := p.full a
  obtain ⟨z,w,v,rfl⟩ := p.full b
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,p.extend_ray,p.extend_space]
  have add (a b c : I → ℝ) : s.form (a+b) c = s.form a c + s.form b c := by
    rw [s.form_symm,s.form_add,s.form_symm c a,s.form_symm c b]
  have smul (x : ℝ) (a b : I → ℝ) : s.form (x • a) b = x * s.form a b := by
    rw [s.form_symm,s.form_smul,s.form_symm]
  simp only [add,smul,s.form_add,s.form_smul,p.perp,p.perp',p.product,h]

end Plane

end QINilpotent.PaperII.LightFrame
