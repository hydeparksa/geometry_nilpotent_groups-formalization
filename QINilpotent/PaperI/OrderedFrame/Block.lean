module

public import QINilpotent.PaperI.OrderedFrame.Radical

/-! The missing block of a radical matrix. Subtracting the available
squares clears every other diagonal entry and rules out any further
coordinate projection. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

noncomputable def squaresPart : U →ₗ[ℝ] U :=
  ∑ i, (T.T (F.e i) (F.e i)).smulRight (square F i)

theorem squaresPart_apply (v : U) :
    squaresPart F v = ∑ i, T.T (F.e i) (F.e i) v • square F i := by
  simp [squaresPart]

theorem squaresPart_passive (v : U) : squaresPart F v ∈ T.first := by
  rw [squaresPart_apply]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (square_passive F i))

theorem square_at (i j : ι) :
    T.T (F.e j) (F.e j) (square F i) = if j = i ∧ Available F i then 1 else 0 := by
  by_cases h : Available F i
  · simp [square_diag F h,h]
  simp [square,h]

theorem squaresPart_diag (v : U) (j : ι) :
    T.T (F.e j) (F.e j) (squaresPart F v) =
      if Available F j then T.T (F.e j) (F.e j) v else 0 := by
  rw [squaresPart_apply,map_sum]
  simp only [map_smul,square_at,smul_eq_mul,ite_and,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

noncomputable def block : U →ₗ[ℝ] Miss F → Miss F → ℝ :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (T.T (F.e i) (F.e j)).comp (remainder F)

theorem block_apply (v : U) (i j : Miss F) :
    block F v i j = T.T (F.e i) (F.e j) (remainder F v) := rfl

variable (h : Reduced T)
include h

theorem block_passive {v : U} (hs : ∀ i j, block F v i j = block F v j i) :
    remainder F v ∈ T.first :=
  passive_of_symmetric F h (remainder_mem F v) hs

theorem block_diagonal {v : U} (hs : ∀ i j, block F v i j = block F v j i)
    {i j : Miss F} (he : i ≠ j) : block F v i j = 0 :=
  F.diagonal _ (block_passive F h hs) _ _ (fun e => he (Subtype.ext e))

theorem block_excludes (i : Miss F) {v : U} (hs : ∀ j k, block F v j k = block F v k j)
    (diag : ∀ j, block F v j j = if j = i then 1 else 0) : False := by
  apply i.property
  refine ⟨remainder F v - squaresPart F (remainder F v),
    T.first.sub_mem (block_passive F h hs) (squaresPart_passive F _),fun j => ?_⟩
  rw [map_sub,squaresPart_diag]
  by_cases hj : Available F j
  · have ne : j ≠ i := fun e => i.property (e ▸ hj)
    simp [hj,ne]
  rw [ite_eq_right hj,sub_zero]
  simpa only [block_apply,Subtype.ext_iff] using diag ⟨j,hj⟩

end Ordered

end QINilpotent.PaperI
