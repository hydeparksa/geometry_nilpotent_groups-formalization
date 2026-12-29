module

public import QINilpotent.PaperI.MarkRows.Values

/-! The contraction is the Bochner integral of the pointwise bilinear map, with integrability proved from the two Hilbert bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {Ω U W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {p q : Values U (Hilbert μ)} {x y : Ω → U}
namespace Realises

omit [FiniteDimensional ℝ U] in
theorem product (h : Realises p x) (k : Realises q y) (f g : Dual ℝ U) :
    Integrable (fun ω => f (x ω) * g (y ω)) μ ∧
      (∫ ω, f (x ω) * g (y ω) ∂μ) = ⟪p f,q g⟫ := by
  have he : (fun ω => ⟪p f ω,q g ω⟫) =ᵐ[μ] fun ω => f (x ω) * g (y ω) := by
    filter_upwards [h f,k g] with ω a b
    rw [a,b,Real.inner_apply]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (p f) (q g)).congr he,
    (integral_congr_ae he.symm).trans (L2.inner_def _ _).symm⟩

theorem expectation (h : Realises p x) (k : Realises q y) (β : U →ₗ[ℝ] U →ₗ[ℝ] W) :
    Integrable (fun ω => β (x ω) (y ω)) μ ∧
      (∫ ω, β (x ω) (y ω) ∂μ) = pair β p q := by
  let b := finBasis ℝ U
  let F := fun i j ω => (b.coord i (x ω) * b.coord j (y ω)) • β (b i) (b j)
  have he (ω) : β (x ω) (y ω) = ∑ i, ∑ j, F i j ω := by
    simp only [F,mul_smul,Basis.coord_apply,← Finset.smul_sum,
      ← map_smul (β _),← map_sum,b.sum_repr]
    have h' := congrArg (fun z => β z (y ω)) (b.sum_repr (x ω))
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using h'.symm
  have hi (i j) : Integrable (F i j) μ :=
    (h.product k _ _).1.smul_const _
  have hi' (i) : Integrable (fun ω => ∑ j, F i j ω) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hi' i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i),pair_formula]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => (integral_smul_const _ _).trans <|
    congrArg (· • β (b i) (b j)) (h.product k (b.coord i) (b.coord j)).2

end Realises

end QINilpotent.PaperI.Mark
