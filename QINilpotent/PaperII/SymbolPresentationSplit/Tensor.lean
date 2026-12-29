module

public import QINilpotent.PaperII.SymbolPresentationFree.Right
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Tensor products carry the infinitesimal action and its adjoint. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T] {q : ℕ}

noncomputable def actTensor (X : End ℂ E) (Y : End ℂ F) : End ℂ (E ⊗[ℂ] F) :=
  TensorProduct.map X LinearMap.id + TensorProduct.map LinearMap.id Y

theorem actTensor_tmul (X : End ℂ E) (Y : End ℂ F) (x : E) (y : F) :
    actTensor X Y (x ⊗ₜ[ℂ] y) = (X x) ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] (Y y) := by
  rw [actTensor,LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearMap.id_apply]

theorem actTensor_adjoint {X X' : End ℂ E} {Y Y' : End ℂ F}
    (h : ∀ x y, inner ℂ (X x) y = inner ℂ x (X' y))
    (t : ∀ x y, inner ℂ (Y x) y = inner ℂ x (Y' y)) (u v : E ⊗[ℂ] F) :
    inner ℂ (actTensor X Y u) v = inner ℂ u (actTensor X' Y' v) := by
  induction u using TensorProduct.inductionOn with
  | add u w a b => rw [map_add,inner_add_left,inner_add_left,a,b]
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v w a b => rw [map_add,inner_add_right,inner_add_right,a,b]
    | tmul v w =>
      simp only [actTensor_tmul,inner_add_left,inner_add_right,TensorProduct.inner_tmul,h,t]

theorem map_adjoint {X X' : End ℂ E} {Y Y' : End ℂ F}
    (h : ∀ x y, inner ℂ (X x) y = inner ℂ x (X' y))
    (t : ∀ x y, inner ℂ (Y x) y = inner ℂ x (Y' y)) (u v : E ⊗[ℂ] F) :
    inner ℂ (TensorProduct.map X Y u) v = inner ℂ u (TensorProduct.map X' Y' v) := by
  induction u using TensorProduct.inductionOn with
  | add u w a b => rw [map_add,inner_add_left,inner_add_left,a,b]
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v w a b => rw [map_add,inner_add_right,inner_add_right,a,b]
    | tmul v w => simp only [TensorProduct.map_tmul,TensorProduct.inner_tmul,h,t]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable def join (A : E →ₗ[ℂ] Free T) (B : F →ₗ[ℂ] Free T) :
    E ⊗[ℂ] F →ₗ[ℂ] Free T :=
  TensorProduct.lift (((LieAlgebra.ad ℂ (Free T)).toLinearMap.comp A).compl₂ B)

omit [FiniteDimensional ℂ T] in
theorem join_tmul (A : E →ₗ[ℂ] Free T) (B : F →ₗ[ℂ] Free T) (x : E) (y : F) :
    join A B (x ⊗ₜ[ℂ] y) = ⁅A x,B y⁆ := rfl

theorem join_range {A : E →ₗ[ℂ] Free T} {B : F →ₗ[ℂ] Free T} (d : 0 < q)
    (a : A.range = part T 1) (b : B.range = part T q) :
    (join A B).range = part T (q+1) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add u v p t => rw [map_add]; exact Submodule.add_mem _ p t
    | tmul x y =>
      rw [join_tmul,add_comm]
      exact part_bracket (a ▸ LinearMap.mem_range_self A x) (b ▸ LinearMap.mem_range_self B y)
  apply right_span d
  intro x y z
  obtain ⟨v,e⟩ := show generator T x ∈ A.range by rw [a];exact part_one x
  obtain ⟨w,rfl⟩ := show y ∈ B.range by rwa [b]
  exact ⟨v ⊗ₜ[ℂ] w,by rw [join_tmul,e]⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
