module

public import QINilpotent.PaperII.Neutral.Support

/-! A covector dual to the new direction cancels insertion. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

theorem separator (hx : x ∉ M) :
    ∃ ξ : L →L[ℝ] ℝ, ξ x = 1 ∧ ∀ y ∈ M, ξ y = 0 := by
  have hn : M.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  refine ⟨(f.comp M.mkQ).toContinuousLinearMap, hf, fun y hy => ?_⟩
  change f (M.mkQ y) = 0
  rw [show M.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hy, map_zero]

theorem cancel_value {ξ : L →L[ℝ] ℝ} (hx : ξ x = 1) (hm : ∀ y ∈ M, ξ y = 0)
    (hC : C ∈ part M n) (a : Form L n) : insertAt n x C (wedge ξ a) = C a := by
  refine Submodule.span_induction (p := fun D _ => insertAt n x D (wedge ξ a) = D a)
    ?_ ?_ ?_ ?_ hC
  · rintro _ ⟨v,hv,rfl⟩
    rw [insert_simple,simple_apply,wedge_apply,Fin.sum_univ_succ,simple_apply]
    have hz (k : Fin n) : ξ (Matrix.vecCons x v k.succ) = 0 := hm _ (hv k)
    simp only [hz,zero_mul,smul_zero,Finset.sum_const_zero,add_zero,Fin.val_zero,
      pow_zero,one_smul,Matrix.cons_val_zero,hx,one_mul]
    rfl
  · rw [map_zero]; rfl
  · intro B D _ _ hB hD
    rw [map_add]
    exact congrArg₂ (· + ·) hB hD
  · intro r B _ hB
    rw [map_smul]
    exact congrArg (r • ·) hB

theorem insert_inj {B : Chain L n} (hx : x ∉ M) (hB : B ∈ part M n) (hC : C ∈ part M n)
    (eq : insertAt n x B = insertAt n x C) : B = C := by
  obtain ⟨ξ,ho,hz⟩ := separator hx
  apply ContinuousLinearMap.ext
  intro a
  rw [← cancel_value ho hz hB,eq,cancel_value ho hz hC]

end QINilpotent.PaperII.Neutral
