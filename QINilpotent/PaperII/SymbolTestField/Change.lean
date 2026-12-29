module

public import QINilpotent.PaperII.SymbolTestField.Family

/-! Dualise a correction on chains and apply it in the chosen frame to the
smooth coefficient field. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    {θ : G → Form L n} {σ : fullGroup H.horizontal}

noncomputable def transpose {k : ℕ} (J : Chain L n →ₗ[ℝ] Chain L k) :
    Form L k →L[ℝ] Form L n := by
  let A := (LinearMap.toContinuousLinearMap.symm.toLinearMap.comp J).comp
    LinearMap.toContinuousLinearMap.toLinearMap
  exact ((Module.evalEquiv ℝ (Form L n)).symm.toLinearMap.comp
    (A.dualMap.comp (Module.evalEquiv ℝ (Form L k)).toLinearMap)).toContinuousLinearMap

theorem transpose_apply {k : ℕ} (J : Chain L n →ₗ[ℝ] Chain L k)
    (C : Chain L n) (α : Form L k) : C (transpose J α) = J C α := by
  let A := (LinearMap.toContinuousLinearMap.symm.toLinearMap.comp J).comp
    LinearMap.toContinuousLinearMap.toLinearMap
  exact LinearMap.congr_fun ((Module.evalEquiv ℝ (Form L n)).apply_symm_apply
    (A.dualMap ((Module.evalEquiv ℝ (Form L k)) α))) C.toLinearMap

omit [MeasurableSpace G] [BorelSpace G] in
theorem inv_push (σ : fullGroup H.horizontal) (C : Chain L n) :
    pushChain (lift σ⁻¹) _ (pushChain (lift σ) _ C) = C := by
  change pushChain (lift σ⁻¹ * lift σ) _ C = C
  rw [← lift_mul,inv_mul_cancel,lift_one]
  rfl

namespace Approx

variable (b : Limit) (u : Approx H (n+1)) (J : Chain L n →ₗ[ℝ] Chain L (n+1))

noncomputable def twist (σ : fullGroup H.horizontal) :=
  (pushChain (lift σ) _).comp (J.comp (pushChain (lift σ⁻¹) _))

noncomputable def primitive : Approx H n where
  form σ t x := transpose (twist J σ) (u.form σ t x)
  sm σ t := (transpose (twist J σ)).contDiff.comp (u.sm σ t)

theorem read_primitive : (u.primitive J).read vol b = (u.read vol b).comp J := by
  apply LinearMap.ext
  intro C
  funext σ
  apply LinearMap.ext
  intro φ
  rw [LinearMap.comp_apply,read_apply,read_apply]
  congr 1
  funext t
  rw [values,values,LinearMap.comp_apply,LinearMap.comp_apply,observe_apply,observe_apply]
  simp only [primitive,transpose_apply,twist,LinearMap.comp_apply,inv_push]

end Approx

end SymbolTest

end QINilpotent.PaperII
