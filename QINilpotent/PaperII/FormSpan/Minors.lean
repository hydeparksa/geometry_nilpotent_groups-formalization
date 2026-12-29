module

public import QINilpotent.PaperII.FormSpan.Adjoint

/-! Determinants of scalar coordinates span all alternating
forms. We use only the dimension-one property of top forms. -/
@[expose] public section
namespace QINilpotent.PaperII.FormSpan
open Module Filter Topology Set Metric NNReal Forms
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] {d : ℕ}
    {α β : Form V d} {W : Submodule ℝ (Form V d)}

theorem determinant {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (W : Submodule ℝ (Form U d))
    (h : ∀ A : U →L[ℝ] Leaf.Box d, (Leaf.top d).compContinuousLinearMap A ∈ W)
    (A : U →L[ℝ] EuclideanSpace ℝ (Fin d)) (β : Form (EuclideanSpace ℝ (Fin d)) d) :
    β.compContinuousLinearMap A ∈ W := by
  let L := EuclideanSpace.equiv (Fin d) ℝ
  let t := β.compContinuousLinearMap L.symm.toContinuousLinearMap
  have b : β.compContinuousLinearMap A =
      t.compContinuousLinearMap (L.toContinuousLinearMap.comp A) := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp [t,Function.comp_def]
  rw [b,Forms.top_eq (Pi.basisFun ℝ (Fin d)) t]
  exact W.smul_mem _ (h _)

theorem minors (W : Submodule ℝ (Form V d))
    (h : ∀ A : V →L[ℝ] Leaf.Box d, (Leaf.top d).compContinuousLinearMap A ∈ W) :
    W = ⊤ := by
  apply span
  intro α t
  suffices z : α = 0 by rw [z]; exact W.zero_mem
  apply ContinuousAlternatingMap.ext
  intro v
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A := (b.constr ℝ v).toContinuousLinearMap
  have a : A ∘ b = v := funext fun j => b.constr_basis ℝ v j
  have w := DFunLike.congr_fun (vanishes (A := A) t (determinant W h _)) (⇑b)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,a] at w
  exact w

end QINilpotent.PaperII.FormSpan
