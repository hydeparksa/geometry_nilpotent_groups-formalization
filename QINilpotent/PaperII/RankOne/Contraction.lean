module

public import QINilpotent.PaperII.RankOne.Weights

/-! Orthogonal contraction of two parameter slots is invariant under the chamber group. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U)

variable {I F E : Type*} [Fintype I] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup E] [Module ℝ E]

theorem resolve (a : A ∈ operators (Mstar M D)) (b : OrthonormalBasis I ℝ U) (x : U) :
    ∑ i, ⟪d.change A (b i),x⟫ • d.change A (b i) = x := by
  obtain ⟨y,rfl⟩ : ∃ y, d.change A y = x := by
    refine ⟨d.change (A†) x,?_⟩
    simpa only [ContinuousLinearMap.adjoint_adjoint] using d.inverse (adj_Mstar a) x
  simp_rw [d.isometry a,← map_smul]
  rw [← map_sum,b.sum_repr']

theorem trace (a : A ∈ operators (Mstar M D)) (b : OrthonormalBasis I ℝ U)
    (F₁ : U →ₗ[ℝ] E →ₗ[ℝ] F) (F₂ : U →ₗ[ℝ] E) :
    ∑ i, F₁ (d.change A (b i)) (F₂ (d.change A (b i))) = ∑ i, F₁ (b i) (F₂ (b i)) := by
  calc
    _ = ∑ i, ∑ j, ⟪b j,d.change A (b i)⟫ • F₁ (d.change A (b i)) (F₂ (b j)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← map_smul]
      rw [← map_sum,← map_sum,b.sum_repr']
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have eq := congrArg (fun u => F₁ u (F₂ (b j))) (d.resolve a b (b j))
      simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        real_inner_comm _ (b j)] using eq

end Data

end QINilpotent.PaperII.RankOne
