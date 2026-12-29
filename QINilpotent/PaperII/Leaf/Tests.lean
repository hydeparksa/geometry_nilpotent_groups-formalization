module

public import QINilpotent.PaperII.Leaf.Factor
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! A countable family of bounded smooth real tests separates
finite measures. Use sine and cosine at a dense sequence of frequencies. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {ρ τ : Measure W} [IsFiniteMeasure ρ] [IsFiniteMeasure τ]

open TopologicalSpace Complex

omit [FiniteDimensional ℝ W] in
theorem wave_int (ρ : Measure W) [IsFiniteMeasure ρ] (ξ : W →L[ℝ] ℝ) :
    Integrable (fun y => Complex.exp (ξ y * I)) ρ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards with y using (norm_exp_ofReal_mul_I _).le

omit [FiniteDimensional ℝ W] in
theorem wave_cont (ρ : Measure W) [IsFiniteMeasure ρ] : Continuous (charFunDual ρ) := by
  simp_rw [show charFunDual ρ = fun ξ : W →L[ℝ] ℝ =>
    ∫ y, Complex.exp (ξ y * I) ∂ρ from rfl]
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun ξ => (wave_int ρ ξ).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · exact fun _ => Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le
  filter_upwards with y
  fun_prop

noncomputable def test (j : ℕ × Bool) (x : W) : ℝ :=
  let v := denseSeq (W →L[ℝ] ℝ) j.1 x
  if j.2 then Real.sin v else Real.cos v

omit [MeasurableSpace W] [BorelSpace W] in
theorem test_smooth (j : ℕ × Bool) : ContDiff ℝ ∞ (test j : W → ℝ) := by
  rcases j with ⟨n,_|_⟩ <;> unfold test <;> simp <;> fun_prop

omit [MeasurableSpace W] [BorelSpace W] in
theorem test_bound (j : ℕ × Bool) (x : W) : ‖test j x‖ ≤ 1 := by
  rcases j with ⟨n,_|_⟩ <;>
    simp [test,Real.norm_eq_abs,Real.abs_cos_le_one,Real.abs_sin_le_one]

theorem test_ext (h : ∀ j, (∫ x, test j x ∂ρ) = ∫ x, test j x ∂τ) : ρ = τ := by
  apply Measure.ext_of_charFunDual
  apply (denseRange_denseSeq _).equalizer (wave_cont ρ) (wave_cont τ)
  funext n
  let ξ := denseSeq (W →L[ℝ] ℝ) n
  change charFunDual ρ ξ = charFunDual τ ξ
  rw [charFunDual_apply,charFunDual_apply]
  apply Complex.ext
  · rw [← show _ = Complex.re _ from integral_re (wave_int ρ ξ),
      ← show _ = Complex.re _ from integral_re (wave_int τ ξ)]
    simpa [RCLike.re_to_complex,exp_ofReal_mul_I_re,test,ξ] using! h (n,false)
  · rw [← show _ = Complex.im _ from integral_im (wave_int ρ ξ),
      ← show _ = Complex.im _ from integral_im (wave_int τ ξ)]
    simpa [RCLike.im_to_complex,exp_ofReal_mul_I_im,test,ξ] using! h (n,true)

end QINilpotent.PaperII.Leaf
