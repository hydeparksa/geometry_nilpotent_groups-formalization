module

public import QINilpotent.PaperII.Neutral.Slots
public import QINilpotent.PaperII.Neutral.Independent

/-! The sign character comes from the full positive determinant. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

omit [FiniteDimensional ℝ L] in
theorem part_ext {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : Chain L n →ₗ[ℝ] E} (h : ∀ u : Fin n → L, (∀ j, u j ∈ M) → f (simple u) = g (simple u))
    (hC : C ∈ part M n) : f C = g C := by
  refine Submodule.span_induction (p := fun D _ => f D = g D) ?_ ?_ ?_ ?_ hC
  · rintro _ ⟨v,hv,rfl⟩
    exact h _ hv
  · rw [map_zero,map_zero]
  · intro B D _ _ hB hD
    rw [map_add,map_add,hB,hD]
  · intro r B _ hB
    rw [map_smul,map_smul,hB]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem pile_change (b : Basis (Fin s) ℝ U) (f : U →ₗ[ℝ] L) (g : U →ₗ[ℝ] U)
    (C : Chain L n) : pile n (f ∘ g ∘ b) C = g.det • pile n (f ∘ b) C := by
  refine part_ext (M := ⊤) (f := pile n (f ∘ g ∘ b)) (g := g.det • pile n (f ∘ b))
    ?_ (by rw [part_top]; trivial : C ∈ part ⊤ n)
  intro u _
  change pile n _ (simple u) = g.det • pile n _ (simple u)
  rw [pile_simple,pile_simple]
  apply ContinuousLinearMap.ext
  intro a
  let t := (onFrame u a).compLinearMap f
  change t (g ∘ b) = g.det * t b
  conv => lhs; rw [t.eq_smul_basis_det b]
  rw [smul_apply,smul_eq_mul,b.det_comp,b.det_self,mul_one,mul_comm]

theorem pile_action (b : Basis (Fin s) ℝ U) (f : U →ₗ[ℝ] L) (A : L →L[ℝ] L)
    (g : U →ₗ[ℝ] U) (hg : ∀ y, A (f y) = f (g y)) (C : Chain L n) :
    pushChain A _ (pile n (f ∘ b) C) = g.det • pile n (f ∘ b) (pushChain A n C) := by
  rw [push_pile,show A ∘ f ∘ b = f ∘ g ∘ b from funext (fun j => hg (b j)),pile_change]

end QINilpotent.PaperII.Neutral
