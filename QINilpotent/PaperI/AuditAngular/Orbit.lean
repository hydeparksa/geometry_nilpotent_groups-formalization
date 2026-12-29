module

public import QINilpotent.PaperI.ChoiceFlag.Flag

/-! If the second derivative nearly equals minus the square of a frequency times the vector, its orbit is nearly harmonic. -/
@[expose] public section
namespace QINilpotent.PaperI.Angular
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

open Threshold Frequency Real
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L} {x y z : E}
    {p r s : ℝ}

noncomputable def predictor (e : ExpChart G L) (S : Action G E) (Y : L)
    (x y : E) (p a t : ℝ) :=
  cos (p⁻¹ * (a-t)) • S.T (e.exp (t • Y)) x +
  (p * sin (p⁻¹ * (a-t))) • S.T (e.exp (t • Y)) y

theorem predict_deriv (d : S.HasD e Y x y) (d' : S.HasD e Y y z) (hp : 0 < p) (a t : ℝ) :
    HasDerivAt (predictor e S Y x y p a)
      ((p⁻¹ * sin (p⁻¹ * (a-t))) • S.T (e.exp (t • Y)) (x + p^2 • z)) t := by
  have q : HasDerivAt (fun t => p⁻¹ * (a-t)) (-p⁻¹) t := by
    simpa using (((hasDerivAt_id' t).const_sub a).const_mul p⁻¹)
  have h := (q.cos.smul (d.line t)).add ((q.sin.const_mul p).smul (d'.line t))
  convert h using 1 <;> try rfl
  simp only [map_add,map_smul,smul_add,smul_smul]
  rw [show p⁻¹ * sin (p⁻¹ * (a-t)) * p^2 = p * sin (p⁻¹ * (a-t)) by field_simp,
    show p * (cos (p⁻¹ * (a-t)) * -p⁻¹) = -cos (p⁻¹ * (a-t)) by field_simp]
  module

theorem predict (d : S.HasD e Y x y) (d' : S.HasD e Y y z) (hp : 0 < p) (a : ℝ) :
    ‖S.T (e.exp (a • Y)) x - (cos (p⁻¹*a) • x + (p*sin (p⁻¹*a)) • y)‖ ≤
      p⁻¹ * ‖x + p^2 • z‖ * |a| := by
  have h (t) := predict_deriv d d' hp a t
  have b (t) : ‖deriv (predictor e S Y x y p a) t‖ ≤ p⁻¹ * ‖x + p^2 • z‖ := by
    rw [(h t).deriv,norm_smul,S.norm,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (inv_pos.mpr hp).le (abs_sin_le_one _)) (norm_nonneg _)
  have q := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (h t).differentiableAt) (fun t _ => b t) (mem_univ 0) (mem_univ a)
  simpa only [predictor,sub_self,mul_zero,cos_zero,sin_zero,one_smul,zero_smul,add_zero,
    sub_zero,e.zero,S.one,Real.norm_eq_abs] using q

theorem symmetric (d : S.HasD e Y x y) (d' : S.HasD e Y y z) (hp : 0 < p) (a : ℝ) :
    ‖S.T (e.exp (a • Y)) x + S.T (e.exp ((-a) • Y)) x - (2*cos (p⁻¹*a)) • x‖ ≤
      2 * (p⁻¹ * ‖x + p^2 • z‖ * |a|) := by
  have b := predict d d' hp (-a)
  rw [mul_neg,cos_neg,sin_neg,abs_neg] at b
  rw [two_mul (p⁻¹ * _ * _)]
  refine le_trans ?_ ((norm_add_le _ _).trans (add_le_add (predict d d' hp a) b))
  exact le_of_eq (congrArg norm (by module))

end QINilpotent.PaperI.Angular
