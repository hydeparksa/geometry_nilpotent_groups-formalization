module

public import QINilpotent.PaperI.Generation

/-! Paper I, sentences following th:main. The Lie isomorphism descends to each lower central quotient. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open LieModule Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem lower_quotient (f : L ≃ₗ⁅ℝ⁆ M) (n : ℕ) :
    ∃ B : (L ⧸ layer L n) ≃ₗ⁅ℝ⁆ (M ⧸ layer M n),
      ∀ x, B (LieIdeal.mkQ (layer L n) x) = LieIdeal.mkQ (layer M n) (f x) := by
  have he : (layer L n).toSubmodule.map f.toLinearEquiv.toLinearMap =
      (layer M n).toSubmodule := by
    exact Function.Surjective.lieModule_lcs_map_eq (f := f.toLieHom) (g := f.toLinearEquiv.toLinearMap)
      (fun x y => (f.map_lie x y).symm) f.surjective f.surjective n
  let q : (L ⧸ layer L n) ≃ₗ[ℝ] (M ⧸ layer M n) :=
    Submodule.Quotient.equiv _ _ f.toLinearEquiv he
  have t (x : L) : q (LieIdeal.mkQ (layer L n) x) = LieIdeal.mkQ (layer M n) (f x) := rfl
  refine ⟨{ q with map_lie' := ?_ },t⟩
  intro x y
  obtain ⟨x,rfl⟩ := LieIdeal.surjective_mkQ (layer L n) x
  obtain ⟨y,rfl⟩ := LieIdeal.surjective_mkQ (layer L n) y
  change q ⁅LieIdeal.mkQ (layer L n) x,LieIdeal.mkQ (layer L n) y⁆ = ⁅q _,q _⁆
  rw [← LieHom.map_lie,t,t,t,f.map_lie,LieHom.map_lie]

theorem quotient_class (L : Type*) [LieRing L] [LieAlgebra ℝ L] (n : ℕ) :
    layer (L ⧸ layer L n) n = ⊥ := by
  change lowerCentralSeries ℝ (L ⧸ layer L n) (L ⧸ layer L n) n = ⊥
  rw [← LieIdeal.lowerCentralSeries_map_eq n (LieIdeal.surjective_mkQ (layer L n)),
    LieIdeal.map_eq_bot_iff,LieIdeal.mkQ_ker]
