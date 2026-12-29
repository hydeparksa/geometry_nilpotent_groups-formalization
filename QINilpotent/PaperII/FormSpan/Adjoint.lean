module

public import QINilpotent.PaperII.FormSpan.Pairing

/-! Pulling a form back by the transpose is adjoint to
pullback. The proof expands every argument in an orthonormal basis. -/
@[expose] public section
namespace QINilpotent.PaperII.FormSpan
open Module Filter Topology Set Metric NNReal Forms
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] {d : ℕ}
    {α β : Form V d} {W : Submodule ℝ (Form V d)}

theorem expansion (α : Form V d) (v : Fin d → V) :
    α v = ∑ j, (∏ i, ⟪stdOrthonormalBasis ℝ V (j i),v i⟫) * α (frame V j) := by
  let b := stdOrthonormalBasis ℝ V
  let f := α.toAlternatingMap.toMultilinearMap
  have t := f.map_sum (α := fun _ => Fin (finrank ℝ V)) (fun i j => ⟪b j,v i⟫ • b j)
  have w (i) : ∑ j, ⟪b j,v i⟫ • b j = v i := by
    simpa only [b.repr_apply_apply] using b.sum_repr (v i)
  simp only [w] at t
  refine t.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact f.map_smul_univ (fun i => ⟪b (j i),v i⟫) (fun i => b (j i))

theorem adjoint (A : E →L[ℝ] V) (α : Form V d) (β : Form E d) :
    pair V d α (β.compContinuousLinearMap (A†)) =
      pair E d (α.compContinuousLinearMap A) β := by
  simp only [pair_eq,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  conv_lhs =>
    arg 2
    ext j
    rw [expansion β,Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext j
    rw [expansion α,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have t (k) : ⟪stdOrthonormalBasis ℝ E (i k), (A† ∘ frame V j) k⟫ =
      ⟪stdOrthonormalBasis ℝ V (j k), (A ∘ frame E i) k⟫ := by
    rw [Function.comp_apply,real_inner_comm,ContinuousLinearMap.adjoint_inner_left]
    rfl
  simp only [t]
  ring

theorem vanishes (h : ∀ β ∈ W, pair V d α β = 0) {A : E →L[ℝ] V}
    (m : ∀ β : Form E d, β.compContinuousLinearMap (A†) ∈ W) :
    α.compContinuousLinearMap A = 0 := by
  apply definite
  rw [← adjoint]
  exact h _ (m _)

end QINilpotent.PaperII.FormSpan
