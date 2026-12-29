module

public import QINilpotent.PaperII.PlaneAxes.Basis

/-! The restrictions of the tests span all forms of codimension one on every orbit plane. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}

theorem omitting (t : FormSpan.Tests J B W) {b : Basis (Fin (d+1)) ℝ R} {j : Fin (d+1)}
    (m : (b j : V) ∈ axes J B R) (a : A ∈ MatrixGroup.principal J) (θ : Form R d) :
    ∃ β ∈ W, β.compContinuousLinearMap (A.comp R.subtypeL) =
      θ.compContinuousLinearMap (GraphLabel.drop b j) := by
  obtain ⟨C,c,D,r⟩ := factor_drop m
  obtain ⟨g,_,rfl⟩ := principal_sub J a
  refine ⟨_,t _ (principal_mul c (principal_inv a)) (θ.compContinuousLinearMap D),?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  have p (y : R) : D (B.orthogonalProjectionOnto ((C * operator g⁻¹) (operator g y.val))) =
      GraphLabel.drop b j y := by
    change D (B.orthogonalProjectionOnto ((C * operator g⁻¹ * operator g) y.val)) = _
    rw [mul_assoc,inv_op,mul_one,r]
  exact congrArg θ (funext fun i => p (v i))

theorem restrictions (t : FormSpan.Tests J B W) (m : Submodule.span ℝ (axes J B R) = R)
    (n : finrank ℝ R = d + 1) (a : A ∈ MatrixGroup.principal J) (θ : Form R d) :
    ∃ β ∈ W, β.compContinuousLinearMap (A.comp R.subtypeL) = θ := by
  obtain ⟨b,r⟩ := axis_basis m n
  choose β k e using fun j => omitting t (r j) a θ
  refine ⟨∑ j, β j,Submodule.sum_mem _ (fun j _ => k j),?_⟩
  rw [← GraphLabel.split b θ]
  simp_rw [← e]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    sum_apply]

theorem on_plane (t : FormSpan.Tests J B W) (m : Submodule.span ℝ (axes J B R) = R)
    (n : finrank ℝ R = d + 1) (a : S ∈ orbit J R) (α : Form V d) :
    ∃ β ∈ W, (α - β).compContinuousLinearMap S.starProjection = 0 := by
  obtain ⟨A,k,rfl⟩ := a
  obtain ⟨β,l,r⟩ := restrictions t m n k (α.compContinuousLinearMap (A.comp R.subtypeL))
  refine ⟨β,l,?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  have y (i) : ∃ w : R, A w.val = (push A R).starProjection (v i) := by
    obtain ⟨w,p,e⟩ := (push A R).starProjection_apply_mem (v i)
    exact ⟨⟨w,p⟩,e⟩
  choose w hw using y
  have e : (push A R).starProjection ∘ v = (A.comp R.subtypeL) ∘ w := funext fun i => (hw i).symm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,e]
  exact sub_eq_zero.mpr (DFunLike.congr_fun r w).symm

end QINilpotent.PaperII.PlaneTest
