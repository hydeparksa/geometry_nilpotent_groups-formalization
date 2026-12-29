module

public import QINilpotent.PaperII.Hankel.Orientation

/-! The abelian Carnot group of the complex plane. The
group notation is a type tag, so the measure and all integrals
agree definitionally with the ordinary ones on the plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Plane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Hankel



abbrev C := Multiplicative ℂ

noncomputable def vol : Measure C := (volume : Measure ℂ)

instance : IsHaarMeasure vol where
  lt_top_of_isCompact _ h := IsCompact.measure_lt_top (μ := (volume : Measure ℂ)) h
  open_pos U h t := IsOpen.measure_ne_zero (U := (U : Set ℂ)) (volume : Measure ℂ) h t
  map_mul_left_eq_self g := IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℂ)) g.toAdd

noncomputable def chart : ExpChart C ℂ where
  exp := Homeomorph.ofAdd
  zero := rfl
  line v s t := congrArg Multiplicative.ofAdd (add_smul s t v)
  smooth := by
    change DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1 + p.2) 0
    fun_prop

theorem abelian : chart.ad = 0 := by
  have b : (fun x => chart.Ad (chart.exp x)) = fun _ => ContinuousLinearMap.id ℝ ℂ := by
    funext x
    apply ContinuousLinearMap.ext
    intro z
    apply chart.exp.injective
    rw [chart.exp_Ad,mul_comm (chart.exp x),mul_inv_cancel_right]
    rfl
  rw [ExpChart.ad,b,fderiv_const_apply]

noncomputable def dilations : Dilations C where
  δ r := if h : 0 < r then
    AddEquiv.toMultiplicative (LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 r h.ne')).toAddEquiv
    else MulEquiv.refl C
  scale := by
    intro r h x y
    rw [dite_eq_left h]
    change dist (r • x.toAdd) (r • y.toAdd) = r * dist x.toAdd y.toAdd
    rw [dist_smul₀,Real.norm_of_nonneg h.le]

theorem stratified : Stratified chart dilations (LinearMap.id : ℂ →ₗ[ℝ] ℂ) 1 where
  smooth := by
    change ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 + p.2)
    fun_prop
  injective := Function.injective_id
  scale := by
    intro r h x
    simp only [dilations,dite_eq_left h]
    rfl
  total := by
    apply top_unique
    exact le_iSup_of_le 0 (by rw [stratum,LinearMap.range_id])
  stop := by
    rw [stratum]
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨_,_,_,rfl⟩
    simp [abelian]

theorem flat : Flat chart LinearMap.id (ContinuousLinearMap.id ℝ ℂ) := by
  intro z w
  simp [abelian]

end QINilpotent.PaperII.Plane
