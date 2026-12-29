module

public import QINilpotent.PaperII.SymbolComplexRelation.Theorem
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.IdealOperations

/-! Free Lie algebra on a finite-dimensional complex vector space, via a basis. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

noncomputable abbrev Free (E : Type*) [AddCommGroup E] [Module ℂ E] :=
  FreeLieAlgebra ℂ (Fin (finrank ℂ E))

noncomputable def generator (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    E →ₗ[ℂ] Free E :=
  (Module.finBasis ℂ E).constr ℂ (FreeLieAlgebra.of ℂ)

theorem generator_basis (i) :
    generator E (Module.finBasis ℂ E i) = FreeLieAlgebra.of ℂ i :=
  (Module.finBasis ℂ E).constr_basis ℂ _ _

section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

noncomputable def lift (f : E →ₗ[ℂ] L) : Free E →ₗ⁅ℂ⁆ L :=
  FreeLieAlgebra.lift ℂ (f ∘ Module.finBasis ℂ E)

theorem lift_generator (f : E →ₗ[ℂ] L) (x : E) : lift f (generator E x) = f x := by
  have t : (lift f).toLinearMap.comp (generator E) = f := by
    apply (Module.finBasis ℂ E).ext
    intro i
    rw [LinearMap.comp_apply,generator_basis]
    exact FreeLieAlgebra.lift_of_apply _ _
  exact LinearMap.congr_fun t x

theorem hom_ext {f g : Free E →ₗ⁅ℂ⁆ L} (h : ∀ x, f (generator E x) = g (generator E x)) :
    f = g := by
  apply FreeLieAlgebra.hom_ext
  intro i
  rw [← generator_basis (E := E)]
  exact h _

end

theorem generates (N : LieSubalgebra ℂ (Free E)) (h : ∀ v, generator E v ∈ N) : N = ⊤ := by
  let f : E →ₗ[ℂ] N := (generator E).codRestrict N.toSubmodule h
  have e : N.incl.comp (lift f) = LieHom.id :=
    hom_ext (fun x => by rw [LieHom.comp_apply,lift_generator]; rfl)
  apply top_unique
  intro x _
  have g : (lift f x).val = x := DFunLike.congr_fun e x
  exact g ▸ (lift f x).property

theorem free_induction {motive : Free E → Prop} (x : Free E)
    (gen : ∀ v, motive (generator E v)) (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (mul : ∀ t : ℂ, ∀ u, motive u → motive (t • u))
    (bracket : ∀ u v, motive u → motive v → motive ⁅u,v⁆) : motive x := by
  let N : LieSubalgebra ℂ (Free E) := {
    carrier := {u | motive u}
    zero_mem' := zero
    add_mem' := fun hx hy => add _ _ hx hy
    smul_mem' := fun t _ hx => mul t _ hx
    lie_mem' := fun hx hy => bracket _ _ hx hy }
  exact (show x ∈ N from (generates N gen).ge trivial)

end SymbolComplex.Presentation

end QINilpotent.PaperII
