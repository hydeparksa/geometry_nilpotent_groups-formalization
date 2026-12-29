module

public import QINilpotent.PaperII.FaceCut.Basis

/-! Determinants on invariant subspaces, in particular on a subspace where a map is conjugate to its square. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {M : Submodule ℝ L} {A B : L →L[ℝ] L} {r : ℝ} {n s : ℕ}

def Scales (M : Submodule ℝ L) (A : L →L[ℝ] L) (r : ℝ) :=
  ∃ g : M →ₗ[ℝ] M, (∀ y : M, A y = (g y : L)) ∧ g.det = r

namespace Scales

theorem on_pile [FiniteDimensional ℝ L] (h : Scales M A r) (b : Basis (Fin s) ℝ M) (C : Chain L n) :
    pushChain A _ (pile n (M.subtype ∘ b) C) = r • pile n (M.subtype ∘ b) (pushChain A n C) := by
  obtain ⟨g,f,rfl⟩ := h
  exact pile_action b M.subtype A g f C

theorem diagonal {ι : Type*} [Fintype ι] (b : Basis ι ℝ M) (w : ι → ℝ)
    (h : ∀ i, A (b i) = w i • (b i : L)) : Scales M A (∏ i, w i) := by
  classical
  let g := b.constr ℝ fun i => w i • b i
  have t (i : ι) : g (b i) = w i • b i := b.constr_basis ℝ _ _
  have f : A.toLinearMap.comp M.subtype = M.subtype.comp g := by
    refine b.ext ?_
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,t,map_smul]
    exact h i
  have d : LinearMap.toMatrix b b g = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply,t,map_smul,Basis.repr_self,Matrix.diagonal_apply,smul_apply]
    by_cases v : i = j <;> simp [v]
  exact ⟨g,fun y => LinearMap.congr_fun f y,by
    rw [← LinearMap.det_toMatrix b,d,Matrix.det_diagonal]⟩

theorem doubling [FiniteDimensional ℝ L] (v : Scales M B r) (q : r ≠ 0)
    (h : ∀ x ∈ M, A x ∈ M) (u : Function.Injective A)
    (t : B * A = A * A * B) : Scales M A 1 := by
  obtain ⟨f,w,rfl⟩ := v
  let g : M →ₗ[ℝ] M := A.toLinearMap.restrict h
  have e : f.comp g = (g.comp g).comp f := by
    ext x
    change (f (g x) : L) = A (A (↑(f x)))
    rw [← w,← w]
    exact DFunLike.congr_fun t (x : L)
  have j : Function.Injective g := fun _ _ c => Subtype.ext (u (congrArg Subtype.val c))
  have p : g.det ≠ 0 := (LinearEquiv.ofInjectiveEndo g j).isUnit_det'.ne_zero
  have k := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_comp,mul_comm f.det] at k
  exact ⟨g,fun _ => rfl,mul_left_cancel₀ p ((mul_right_cancel₀ q k).symm.trans (mul_one _).symm)⟩

end Scales

end QINilpotent.PaperII.Higher
