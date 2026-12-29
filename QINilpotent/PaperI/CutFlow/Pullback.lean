module

public import QINilpotent.PaperI.CutFlow.Frame
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Pulling a scalar one-form from the moving frame to the vector space. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ}
open PaperII.Weak
variable (C : CentralFiltration e c)
variable {F : G → L →L[ℝ] ℝ}

noncomputable def chartForm (e : ExpChart G L) (F : G → L →L[ℝ] ℝ) (x : L) :=
  (F (e.exp x)).comp (e.dexp x)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem chart_left (law : smoothLaw e) (F : G → L →L[ℝ] ℝ) (x v : L) :
    chartForm e F x (e.psi x v) = F (e.exp x) v := by
  rw [chartForm,ContinuousLinearMap.comp_apply,ExpChart.dexp_psi law]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem smooth_form (law : smoothLaw e) (h : smooth e F) :
    ContDiff ℝ ∞ (chartForm e F) := ContDiff.clm_comp h (ExpChart.smooth_dexp law)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem field_product (law : smoothLaw e) (h : smooth e F) (x a b : L) :
    field e a (fun g => F g b) (e.exp x) =
      chartForm e F x (fderiv ℝ (fun y => e.psi y b) x (e.psi x a)) +
        fderiv ℝ (chartForm e F) x (e.psi x a) (e.psi x b) := by
  let ψ := fun y => e.psi y b
  have hp : ContDiff ℝ ∞ ψ := (ExpChart.smooth_psi law).clm_apply contDiff_const
  have hd := ((smooth_form law h).differentiable (by simp) x).hasFDerivAt.clm_apply
    (hp.differentiable (by simp) x).hasFDerivAt
  have he : (fun y => chartForm e F y (ψ y)) = (fun g => F g b) ∘ e.exp :=
    funext fun _ => chart_left law _ _ _
  rw [he] at hd
  have hs : smooth e (fun g => F g b) := ContDiff.clm_apply h contDiff_const
  rw [← frame_der law hs,hd.fderiv]
  rfl

end QINilpotent.PaperI.Cuts
