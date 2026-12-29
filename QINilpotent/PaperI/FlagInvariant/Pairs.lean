module

public import QINilpotent.PaperI.FlagInvariant.Upper

/-! The identity component of the automorphism pairs acts through a connected family on the first factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {t : Triple V Z} {ι : Type*}

def pairs (t : Triple V Z) : Set ((V → V) × (Z → Z)) :=
  {u | ∃ (g : V ≃ₗ[ℝ] V) (k : Z ≃ₗ[ℝ] Z),
    (∀ x y z, t.T (g x) (g y) (g z) = k (t.T x y z)) ∧ (⇑g,⇑k) = u}

theorem pairs_id (t : Triple V Z) : (id,id) ∈ pairs t :=
  ⟨LinearEquiv.refl ℝ V,LinearEquiv.refl ℝ Z,fun _ _ _ => rfl,rfl⟩

def Fixes (A : Set ((V → V) × (Z → Z))) (S : Submodule ℝ V) : Prop :=
  ∀ u ∈ A, ∀ x, u.1 x ∈ S ↔ x ∈ S

theorem Frame.fixes [FiniteDimensional ℝ V] (f : Frame t ι) (r : ℚ) :
    Fixes (pairs t) (f.high r) := by
  rintro _ ⟨g,k,h,rfl⟩
  exact f.invariant r g (symmetry_of_pair h)

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [TopologicalSpace Z]

noncomputable def principal (t : Triple V Z) := connectedComponentIn (pairs t) (id,id)

theorem Frame.fixes_principal [FiniteDimensional ℝ V] (f : Frame t ι) (r : ℚ) :
    Fixes (principal f.leading) (f.high r) := by
  let C := Prod.fst '' principal f.leading
  have c : IsPreconnected C :=
    isPreconnected_connectedComponentIn.image Prod.fst continuous_fst.continuousOn
  have i : id ∈ C := mem_image_of_mem Prod.fst (mem_connectedComponentIn (pairs_id _))
  have s : C ⊆ symmetries f.leading := by
    rintro _ ⟨u,m,rfl⟩
    obtain ⟨g,k,h,rfl⟩ := connectedComponentIn_subset _ _ m
    exact ⟨g,symmetry_of_pair h,rfl⟩
  intro u m
  obtain ⟨g,k,_,rfl⟩ := connectedComponentIn_subset _ _ m
  have a : ⇑g ∈ C := mem_image_of_mem Prod.fst m
  have e := f.connected_high c i s a r
  intro x
  change x ∈ (f.high r).comap g.toLinearMap ↔ _
  rw [e]

end QINilpotent.PaperI.Flag
