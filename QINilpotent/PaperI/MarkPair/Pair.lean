module

public import QINilpotent.PaperI.MarkPair.Fields

/-! Contracting a bilinear map against the scalar Hilbert pairing. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace

variable {E U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)

noncomputable def pair : Values U E →ₗ[ℝ] Values U E →ₗ[ℝ] W :=
  let b := finBasis ℝ U
  LinearMap.mk₂ ℝ (fun p q => ∑ i, ∑ j, ⟪p (b.coord i),q (b.coord j)⟫ • β (b i) (b j))
    (by intros; simp only [LinearMap.add_apply,inner_add_left,add_smul,Finset.sum_add_distrib])
    (by intros; simp only [LinearMap.smul_apply,real_inner_smul_left,mul_smul,Finset.smul_sum])
    (by intros; simp only [LinearMap.add_apply,inner_add_right,add_smul,Finset.sum_add_distrib])
    (by intros; simp only [LinearMap.smul_apply,real_inner_smul_right,mul_smul,Finset.smul_sum])

theorem pair_formula (p q : Values U E) :
    pair β p q = ∑ i, ∑ j, ⟪p ((finBasis ℝ U).coord i),q ((finBasis ℝ U).coord j)⟫ •
      β (finBasis ℝ U i) (finBasis ℝ U j) := rfl

theorem on_simple (v w : U) (x y : E) :
    pair β (simple v x) (simple w y) = ⟪x,y⟫ • β v w := by
  let b := finBasis ℝ U
  have he (i j) : ⟪simple v x (b.coord i),simple w y (b.coord j)⟫ • β (b i) (b j) =
      ⟪x,y⟫ • β (b.repr v i • b i) (b.repr w j • b j) := by
    rw [simple_apply,simple_apply,real_inner_smul_left,real_inner_smul_right,
      Basis.coord_apply,Basis.coord_apply,map_smul β,LinearMap.smul_apply,map_smul]
    simp only [smul_smul]
    ring_nf
  rw [pair_formula]
  change ∑ i, ∑ j, ⟪simple v x (b.coord i),simple w y (b.coord j)⟫ • β (b i) (b j) = _
  simp_rw [he,← Finset.smul_sum,← map_sum,b.sum_repr]
  rw [← LinearMap.sum_apply,← map_sum,b.sum_repr]

end QINilpotent.PaperI.Mark
