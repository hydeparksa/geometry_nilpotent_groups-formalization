module

public import QINilpotent.PaperII.Highest.Transport
public import QINilpotent.PaperII.Entire.Conclusion

/-! A quarter turn spans the skew operators on a real
Euclidean plane. Choose an orthonormal pair to prove all
the assertions simultaneously. -/
@[expose] public section
namespace QINilpotent.PaperII.Quarter
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct
open EntirePlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J K : V →L[ℝ] V}

structure Turn (J : V →L[ℝ] V) : Prop where
  skew : J† = -J
  square : ∀ x, J (J x) = -x
  axis : ∀ K : V →L[ℝ] V, K† = -K → ∃ t : ℝ, K = t • J

open InnerProductSpace

theorem turn (d : finrank ℝ V = 2) : ∃ J : V →L[ℝ] V, Turn J := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr d)
  let J := rankOne ℝ (b 1) (b 0) - rankOne ℝ (b 0) (b 1)
  have f : J (b 0) = b 1 := by simp [J,rankOne_apply,b.inner_eq_ite]
  have g : J (b 1) = -b 0 := by simp [J,rankOne_apply,b.inner_eq_ite]
  have z (x) : ⟪b 0,x⟫ • b 0 + ⟪b 1,x⟫ • b 1 = x := by
    simpa only [Fin.sum_univ_two,b.repr_apply_apply] using b.sum_repr x
  refine ⟨J,?_,?_,?_⟩
  · rw [show J = _ - _ from rfl,map_sub,adjoint_rankOne,adjoint_rankOne,neg_sub]
  · intro x
    rw [← z x]
    simp only [map_add,map_smul,f,g,map_neg,smul_neg,neg_add]
  intro K h
  have p (x y : V) : ⟪x,K y⟫ = -⟪y,K x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,h]
    simp [real_inner_comm y (K x)]
  have q (x : V) : ⟪x,K x⟫ = 0 := by linarith [p x x]
  let t := ⟪b 1,K (b 0)⟫
  have u : K (b 0) = t • b 1 := by simpa [t,q] using (z (K (b 0))).symm
  have w : K (b 1) = -(t • b 0) := by
    simpa [t,q,p (b 0) (b 1)] using (z (K (b 1))).symm
  refine ⟨t,ContinuousLinearMap.ext fun x => ?_⟩
  rw [← z x]
  simp only [map_add,map_smul,smul_apply,f,g,u,w,smul_neg]

end QINilpotent.PaperII.Quarter
