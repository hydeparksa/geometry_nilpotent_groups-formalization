module

public import QINilpotent.PaperII.Euler.Test

/-! An orthogonal map with no fixed vector either negates every
vector or has a rotation plane. Diagonalise the sum with its adjoint. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

open Adapted

def Rotation (U : V →ₗ[ℝ] V) : Prop :=
  ∃ (x : V) (t : ℝ), LinearIndependent ℝ ![U x,x] ∧ U (U x) = t • U x - x

theorem independent_pair (hd : 2 ≤ finrank ℝ V) :
    ∃ x y : V, LinearIndependent ℝ ![x,y] := by
  let _ : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨y,hy⟩ := exists_ne (0 : V)
  obtain ⟨x,hx⟩ := (Submodule.span ℝ {y}).exists_of_finrank_lt
    (by rw [finrank_span_singleton hy]; omega)
  refine ⟨x,y,linearIndependent_fin2.mpr ⟨hy,fun t ht => hx 1 one_ne_zero ?_⟩⟩
  rw [one_smul,← show t • y = x from ht]
  exact Submodule.smul_mem _ t (Submodule.subset_span (by simp))

theorem rotation_or_negation (b : InnerProductSpace.Core ℝ V) (U : V →ₗ[ℝ] V)
    (hi : ∀ x y, b.inner (U x) (U y) = b.inner x y) (hs : Function.Surjective U)
    (hn : ∀ x : V, x ≠ 0 → U x ≠ x) : Rotation U ∨ ∀ x : V, U x = -x := by
  let _ : InnerProductSpace.Core ℝ V := b
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (cd:=b)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let S := U.toContinuousLinearMap
  have inv (x : V) : S ((S†) x) = x := by
    obtain ⟨y,rfl⟩ := hs x
    have e : (S†) (U y) = y := by
      apply ext_inner_left ℝ
      intro z
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hi z y
    rw [e]
    rfl
  have sym : (S + S†)† = S + S† := by rw [map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
  obtain ⟨v,t,a⟩ := symmetric_basis sym
  by_cases rot : Rotation U
  · exact Or.inl rot
  right
  suffices U = -1 by rw [this]; exact fun _ => rfl
  apply v.toBasis.ext
  intro j
  let x := v j
  have hx : x ≠ 0 := v.toBasis.ne_zero j
  change U x = -x
  have he : U (U x) = t j • U x - x := by
    have p : S x + (S†) x = t j • x := (DFunLike.congr_fun a x).trans (diagonal_apply v t j)
    have q := congrArg S p
    rw [map_add,inv,map_smul] at q
    exact eq_sub_of_add_eq q
  obtain ⟨r,hr⟩ : ∃ r : ℝ, r • x = U x := by
    by_contra! h
    exact rot ⟨x,t j,linearIndependent_fin2.mpr ⟨hx,h⟩,he⟩
  have hm : ⟪U x,U x⟫ = ⟪x,x⟫ := hi x x
  rw [← hr,real_inner_smul_left,real_inner_smul_right] at hm
  have hv := (real_inner_self_pos.mpr hx).ne'
  have r2 : r^2 = 1 := mul_right_cancel₀ hv (by linear_combination hm)
  rcases sq_eq_one_iff.mp r2 with rfl | rfl
  · rw [one_smul] at hr
    exact (hn x hx hr.symm).elim
  · rw [← hr,neg_one_smul]

end QINilpotent.PaperII.Euler
