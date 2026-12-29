module

public import QINilpotent.PaperII.ShortExterior.Square
public import QINilpotent.PaperII.Euler.Bracket

/-! Euler's test in a positive grading. We use the Chevalley–Eilenberg differential with trivial coefficients, defined by insertion of the bracket in alternating forms. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}

noncomputable def cochain (B : L →ₗ[ℝ] Module.End ℝ L) (n : ℕ) :
    Form L n →ₗ[ℝ] Form L (n+1) :=
  (algebraic L (n+1)).symm.toLinearMap.comp
    ((d (W := ℝ) 0 (-B) n).comp (algebraic L n).toLinearMap)

theorem cochain_eval (α : Form L n) (v : Fin (n+1) → L) :
    cochain B n α v =
      ∑ i : Fin (n+1), (-1:ℤ)^i.val • ((1/2:ℝ) • ∑ j : Fin n,
        α (Function.update (i.removeNth v) j (-B (v i) (i.removeNth v j)))) := by
  change algebraic L _ (cochain B n α) v = _
  rw [cochain,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply,d,LinearMap.comp_apply,alt_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [symbol_apply,LinearMap.zero_apply,LinearMap.zero_apply,zero_add]
  rfl

theorem scalar (α : Form L 0) : cochain B 0 α = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [cochain_eval]

theorem nil (s : ∀ x y, B x y = -B y x)
    (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) (α : Form L n) :
    cochain B (n+1) (cochain B n α) = 0 := by
  have a : Compatible (W := ℝ) 0 (-B) := by
    refine ⟨?_,?_,by simp⟩
    · intro x y
      change - B x y = - - B y x
      rw [s x y]
    · intro x y z
      simp only [LinearMap.neg_apply,map_neg,neg_neg]
      exact j x y z
  apply (algebraic L _).injective
  simp only [cochain,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply,map_zero]
  exact square a _

theorem natural {P : L →L[ℝ] L} (p : ∀ x y, P (B x y) = B (P x) (P y))
    (α : Form L n) :
    (cochain B n α).compContinuousLinearMap P =
      cochain B n (α.compContinuousLinearMap P) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,cochain_eval,cochain_eval]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_update,map_neg,p]
  rfl

end QINilpotent.PaperII.Audit.Positive
