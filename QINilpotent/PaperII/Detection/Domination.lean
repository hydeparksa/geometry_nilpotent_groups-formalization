module

public import QINilpotent.PaperII.Homology.Class

/-! A single positive combination of a basis chosen in a set S
controls every functional non-negative on S, on the whole span. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

theorem dominating (S : Set W) :
    ∃ y : W, ∀ f : Dual ℝ W, (∀ z ∈ S, 0 ≤ f z) →
      ∀ x ∈ Submodule.span ℝ S, f x ≤ ‖x‖ * f y := by
  obtain ⟨t,sub,_,span,ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  let v : t → W := Subtype.val
  have iv : LinearIndependent ℝ v := ind
  let M := Submodule.span ℝ (range v)
  have he : M = Submodule.span ℝ S := by
    have e : range v = (t : Set W) :=
      Set.ext fun x => ⟨by rintro ⟨a,rfl⟩; exact a.property,fun a => ⟨⟨x,a⟩,rfl⟩⟩
    exact (congrArg (Submodule.span ℝ) e).trans span
  let b : Basis t ℝ M := Basis.span iv
  let g (i : t) := (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖g i‖ • v i,?_⟩
  intro f p x hx
  let u : M := ⟨x,he.symm ▸ hx⟩
  have eq : ∑ i, g i u • v i = x := by
    have d := congrArg M.subtype (b.sum_repr u)
    rw [map_sum] at d
    have q (i : t) : M.subtype (b i) = v i := congrArg M.subtype (Basis.span_apply iv i)
    simp only [map_smul,q] at d
    exact d
  conv_lhs => rw [← eq,map_sum]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((g i).le_opNorm u))
    (p (v i) (sub i.property))

end QINilpotent.PaperII.Detection
