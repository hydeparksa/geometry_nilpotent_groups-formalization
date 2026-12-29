module

public import QINilpotent.PaperII.ShortVector.Algebra
public import QINilpotent.PaperII.VectorModel.Pair

/-! The off-diagonal bracket represents every skew bilinear map. Contract each signed column with the corresponding coordinate vector and divide by two. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set RankOne OrthogonalModel PeriodicModel
open scoped RealInnerProductSpace InnerProduct

namespace Vector
variable {I W V : Type*} [DecidableEq I] [Fintype I] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] (s : Signs ℝ I)
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def column (i : I) : Ambient ℝ I →ₗ[ℝ] (I → ℝ) where
  toFun X j := X (some j) (some i) * s.ε i
  map_add' X Y := by ext; simp [add_mul]
  map_smul' t X := by ext; simp [mul_assoc]

theorem column_lie (i : I) (a b : I → ℝ) :
    column s i ⁅s.block a,s.block b⁆ = a i • b - b i • a := by
  rw [s.block_block]
  funext j
  change s.wedge a b j i * s.ε i = a i * b j - b i * a j
  rw [Signs.wedge,Matrix.sub_apply,Signs.tensor_apply,Signs.tensor_apply]
  linear_combination (a i * b j - b i * a j) * s.sq i

noncomputable def contract (B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] W) : Ambient ℝ I →ₗ[ℝ] W :=
  (2 : ℝ)⁻¹ • ∑ i, (B (Pi.single i 1)).comp (column s i)

theorem contract_lie (B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] W)
    (h : ∀ a b, B b a = -B a b) (a b : I → ℝ) :
    contract s B ⁅s.block a,s.block b⁆ = B a b := by
  have t (v w : I → ℝ) : ∑ i, v i • B (Pi.single i 1) w = B v w := by
    conv_rhs => rw [← Finset.univ_sum_single v,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← LinearMap.smul_apply,← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]
  rw [contract,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [LinearMap.comp_apply,column_lie,map_sub,map_smul,Finset.sum_sub_distrib,t]
  rw [h a b,sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]


theorem factor (d : 3 ≤ Fintype.card I)
    (B : (s.vector d).P →ₗ[ℝ] (s.vector d).P →ₗ[ℝ] W)
    (h : ∀ a b, B b a = -B a b) :
    ∃ F : Ambient ℝ I →ₗ[ℝ] W, ∀ a b : (s.vector d).P, F ⁅a.val,b.val⁆ = B a b := by
  let v : (I → ℝ) →ₗ[ℝ] (s.vector d).P := s.block.rangeRestrict
  let A := B.compl₁₂ v v
  refine ⟨contract s A,?_⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  exact contract_lie s A (fun x y => h (v x) (v y)) x y

end Vector

end QINilpotent.PaperII.Short
