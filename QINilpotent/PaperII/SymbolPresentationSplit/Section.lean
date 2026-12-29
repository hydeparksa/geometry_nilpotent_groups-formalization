module

public import QINilpotent.PaperII.SymbolPresentationSplit.Tensor

/-! The perpendicular section intertwines every action whose adjoint preserves the kernel. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped InnerProductSpace

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup T] [Module ℂ T]

theorem orthogonal_section (f : E →ₗ[ℂ] T) (s : Function.Surjective f) :
    ∃ j : T →ₗ[ℂ] E, (∀ x, f (j x) = x) ∧
      ∀ A B : End ℂ E, (∀ u v, inner ℂ (A u) v = inner ℂ u (B v)) →
        (∀ u ∈ f.ker, B u ∈ f.ker) → ∀ C : End ℂ T, (∀ u, f (A u) = C (f u)) →
        ∀ x, A (j x) = j (C x) := by
  let S := f.kerᗮ
  have t : Function.Surjective (f.domRestrict S) := by
    intro x
    obtain ⟨y,rfl⟩ := s x
    have e : y ∈ f.ker ⊔ S := by
      rw [show f.ker ⊔ S = ⊤ from Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      trivial
    obtain ⟨a,u,b,v,rfl⟩ := Submodule.mem_sup.mp e
    exact ⟨⟨b,v⟩,by rw [LinearMap.domRestrict_apply,map_add,LinearMap.mem_ker.mp u,zero_add]⟩
  obtain ⟨g,b⟩ := (f.domRestrict S).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr t)
  let j := S.subtype.comp g
  have a (x) : f (j x) = x := LinearMap.congr_fun b x
  have v (x) : j x ∈ S := (g x).property
  refine ⟨j,a,?_⟩
  intro A B ad m C e x
  have r : A (j x) ∈ S := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro u t
    rw [ad]
    exact (Submodule.mem_orthogonal' _ _).mp (v x) _ (m u t)
  have z : A (j x) - j (C x) ∈ f.ker :=
    LinearMap.mem_ker.mpr (by rw [map_sub,e,a,a,sub_self])
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp (S.sub_mem r (v _)) _ z))

end SymbolComplex.Presentation

end QINilpotent.PaperII
