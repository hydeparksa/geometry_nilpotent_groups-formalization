module

public import QINilpotent.PaperI.MarkRows.Expect

/-! Integration in scalar rows and the invariant constant vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {p : Values U (Hilbert μ)} {x : Ω → U}

noncomputable def ones (μ : Measure Ω) [IsFiniteMeasure μ] : Hilbert μ := Lp.const 2 μ 1

omit [FiniteDimensional ℝ U] in
theorem ones_real (v : U) : Realises (simple v (ones μ)) (fun _ => v) := by
  intro f
  rw [simple_apply]
  filter_upwards [Lp.coeFn_smul (f v) (ones μ), Lp.coeFn_const 2 μ (1:ℝ)] with ω a b
  rw [a,Pi.smul_apply,ones,b,Function.const_apply,smul_eq_mul,mul_one]

theorem Realises.integrable (h : Realises p x) : Integrable x μ := by
  let b := finBasis ℝ U
  have hi (i) : Integrable (fun ω => b.coord i (x ω)) μ :=
    ((Lp.memLp (p (b.coord i))).integrable (by norm_num)).congr (h _)
  have he : x = fun ω => ∑ i, b.coord i (x ω) • b i := funext fun ω => (b.sum_repr _).symm
  exact he.symm ▸ (integrable_finsetSum Finset.univ (fun i _ => (hi i).smul_const (b i)))

theorem Realises.row_mean (h : Realises p x) (f : Dual ℝ U) :
    f (∫ ω, x ω ∂μ) = ⟪ones μ,p f⟫ := by
  let _ := FiniteDimensional.completeSpace ℝ U
  change f.toContinuousLinearMap _ = _
  rw [← ContinuousLinearMap.integral_comp_comm _ h.integrable,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h f,Lp.coeFn_const 2 μ (1:ℝ)] with ω a b
  rw [Real.inner_apply,ones,b,Function.const_apply,one_mul,a]
  rfl

theorem Realises.mean_zero (h : Realises p x)
    (hz : ∀ f, ⟪ones μ,p f⟫ = 0) : (∫ ω, x ω ∂μ) = 0 := by
  apply (evalEquiv ℝ U).injective
  apply LinearMap.ext
  intro f
  change f _ = f (0:U)
  rw [h.row_mean,hz,map_zero]

end QINilpotent.PaperI.Mark
