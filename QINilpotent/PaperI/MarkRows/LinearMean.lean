module

public import QINilpotent.PaperI.MarkRows.Representative

/-! The mean as a linear map on fields. Each row is paired with the invariant unit. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {Ω U V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
variable [IsFiniteMeasure μ] [FiniteDimensional ℝ U]

noncomputable def mean (μ : Measure Ω) [IsFiniteMeasure μ] : Values U (Hilbert μ) →ₗ[ℝ] U where
  toFun p := (evalEquiv ℝ U).symm ((innerSL ℝ (ones μ)).toLinearMap.comp p)
  map_add' p q := by
    rw [← map_add]
    apply congrArg
    ext
    simp [inner_add_right]
  map_smul' t p := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    ext
    simp [real_inner_smul_right]

theorem mean_apply (p : Values U (Hilbert μ)) (f : Dual ℝ U) :
    f (mean μ p) = ⟪ones μ,p f⟫ :=
  DFunLike.congr_fun ((evalEquiv ℝ U).apply_symm_apply
    ((innerSL ℝ (ones μ)).toLinearMap.comp p)) f

theorem mean_push [FiniteDimensional ℝ V] (f : U →ₗ[ℝ] V) (p : Values U (Hilbert μ)) :
    mean μ (push f p) = f (mean μ p) := by
  apply (evalEquiv ℝ V).injective
  apply LinearMap.ext
  intro g
  change g (mean μ (push f p)) = (g.comp f) (mean μ p)
  rw [mean_apply,mean_apply,push_apply]

theorem mean_const {ν : Measure Ω} [IsProbabilityMeasure ν] (v : U) :
    mean ν (simple v (ones ν)) = v := by
  have he : ⟪ones ν,ones ν⟫ = 1 := by
    rw [L2.inner_def]
    have hh : (fun ω => ⟪ones ν ω,ones ν ω⟫) =ᵐ[ν] (fun _ => (1:ℝ)) := by
      filter_upwards [Lp.coeFn_const 2 ν (1:ℝ)] with ω h
      rw [Real.inner_apply,ones,h,Function.const_apply,one_mul]
    rw [integral_congr_ae hh]
    simp
  apply (evalEquiv ℝ U).injective
  apply LinearMap.ext
  intro f
  change f (mean ν _) = f v
  rw [mean_apply,simple_apply,real_inner_smul_right,he,mul_one]

end QINilpotent.PaperI.Mark
