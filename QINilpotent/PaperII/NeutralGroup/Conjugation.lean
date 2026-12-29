module

public import QINilpotent.PaperII.NeutralGroup.RealForm

/-! Reflection in the real form reverses the complex structure.
Its determinant depends only on the complex dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct
open scoped Submodule

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {J : Module.End ℝ U} {P : Submodule ℝ U}

theorem reflection_reverses (e : P.map J = Pᗮ) (q : J * J = -1) (u : U) :
    P.reflection (J u) = -J (P.reflection u) := by
  obtain ⟨x,a,y,b,rfl⟩ := Submodule.mem_sup.mp (show u ∈ P ⊔ Pᗮ by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; exact Submodule.mem_top)
  have f : J x ∈ Pᗮ := e ▸ (show J x ∈ P.map J from ⟨x,a,rfl⟩)
  have g : J y ∈ P := by
    rw [← e] at b
    obtain ⟨z,k,rfl⟩ := b
    rw [← mul_apply_eq_comp,q,LinearMap.neg_apply,one_apply_eq_self]
    exact P.neg_mem k
  rw [map_add,map_add,map_add,Submodule.reflection_mem_subspace_eq_self a,
    Submodule.reflection_mem_subspace_eq_self g,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg b,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg f,map_add,map_neg,
    neg_add,neg_neg]

theorem conjugation {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : InnerProductSpace.Core ℝ V) (J : Module.End ℝ V) (s : J ∈ (frame b).skew)
    (q : J * J = -1) :
    ∃ C : Module.End ℝ V, (frame b).Orthogonal C ∧ C * C = 1 ∧
      (∀ x, C (J x) = -J (C x)) ∧ LinearMap.det C = (-1 : ℝ) ^ (finrank ℝ V / 2) := by
  let _ : InnerProductSpace.Core ℝ V := b
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (cd:=b)
  let _ : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  obtain ⟨P,e,t⟩ := real_form (J := J) (fun x y => s x y) q
  refine ⟨P.reflection.toLinearEquiv.toLinearMap,fun x y => P.reflection.inner_map_map x y,
    LinearMap.ext P.reflection_reflection,reflection_reverses e q,?_⟩
  rw [P.det_reflection,show finrank ℝ V / 2 = finrank ℝ Pᗮ by omega]

end QINilpotent.PaperII.Rotations
