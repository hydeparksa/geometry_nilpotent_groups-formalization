module

public import QINilpotent.PaperI.MarkAverage.Conclusion

/-! The expectation of a bracket in an algebraic target, including cancellation of both linear terms. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H W : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem Realises.bilinear {p q : Values H (Hilbert μ)} {r : Values W (Hilbert μ)}
    (β : H →ₗ[ℝ] H →ₗ[ℝ] W)
    (h : Realises r (fun ω => β (rep p ω) (rep q ω))) :
    mean μ r = pair β p q := by
  apply (evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro f
  change f (mean μ r) = f (pair β p q)
  have he := (h.push f).integral
  have ht := ((rep_real p).expectation (rep_real q) (β.compr₂ f)).2
  rw [mean_push] at he
  rw [← he,natural β (β.compr₂ f) LinearMap.id f (fun _ _ => rfl)]
  exact ht

omit [FiniteDimensional ℝ W] in
theorem pair_simple (β : H →ₗ[ℝ] H →ₗ[ℝ] W) (x y : H) :
    pair β (simple x (ones μ)) (simple y (ones μ)) = β x y := by
  have hh := (ones_real (μ := μ) (1:ℝ)).row_mean LinearMap.id
  simp only [integral_const,probReal_univ,one_smul,LinearMap.id_apply,simple_apply] at hh
  rw [on_simple,← hh,one_smul]

omit [FiniteDimensional ℝ W] in
theorem split_pair (β : H →ₗ[ℝ] H →ₗ[ℝ] W) (sk : ∀ a b, β a b = -β b a)
    (p q : Values H (Hilbert μ)) :
    pair β p q = β (mean μ p) (mean μ q) + pair β (fluct p) (fluct q) := by
  have he (r : Values H (Hilbert μ)) : mean μ (fluct r) = 0 := by
    rw [fluct_apply,map_sub,mean_const,sub_self]
  have hx (r : Values H (Hilbert μ)) : r = fluct r + simple (mean μ r) (ones μ) := by
    rw [fluct_apply,sub_add_cancel]
  conv_lhs => rw [hx p,hx q]
  rw [map_add (pair β), LinearMap.add_apply,map_add,map_add,pair_simple,
    pair_const β (he p),skew β sk (simple _ _) (fluct q),pair_const β (he q)]
  abel

end QINilpotent.PaperI.Mark
