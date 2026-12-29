module

public import QINilpotent.PaperII.Gradient.Representation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The right translations on real L² form a strongly continuous
orthogonal action, with the same order of multiplication as the
left invariant derivatives. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Sobolev
open OrthogonalAction

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ] [LocallyCompactSpace G]

abbrev Square (μ : Measure G) := Lp ℝ 2 μ

noncomputable def translate (g : G) : Square μ →ₗᵢ[ℝ] Square μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_right μ g)

omit [SecondCountableTopology G] [IsHaarMeasure μ] [LocallyCompactSpace G] in
theorem translate_ae (g : G) (f : Square μ) :
    (translate μ g f : G → ℝ) =ᵐ[μ] fun x => f (x*g) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right μ g)

omit [SecondCountableTopology G] [IsHaarMeasure μ] [LocallyCompactSpace G] in
theorem translate_one (f : Square μ) : translate μ 1 f = f := by
  apply Lp.ext
  simpa only [mul_one] using translate_ae μ 1 f

omit [SecondCountableTopology G] [IsHaarMeasure μ] [LocallyCompactSpace G] in
theorem translate_mul (g h : G) (f : Square μ) :
    translate μ (g*h) f = translate μ g (translate μ h f) := by
  apply Lp.ext
  have t := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae
    (translate_ae μ h f)
  filter_upwards [translate_ae μ (g*h) f,translate_ae μ g (translate μ h f),t] with x a b d
  exact a.trans ((congrArg (fun y => f y) (mul_assoc x g h).symm).trans (b.trans d).symm)

noncomputable def right : OrthogonalAction G (Square μ) where
  act := {
    toFun g := (translate μ g).toContinuousLinearMap
    map_one' := ContinuousLinearMap.ext (translate_one μ)
    map_mul' := fun g h => ContinuousLinearMap.ext (translate_mul μ g h) }
  norm g f := (translate μ g).norm_map f
  cont f := by
    let T (g : G) : C(G,G) := ⟨fun x => x * g,continuous_id.mul continuous_const⟩
    have ct : Continuous T :=
      ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.mul continuous_fst)
    exact (continuous_const (y := f)).compMeasurePreservingLp ct
      (fun g => measurePreserving_mul_right μ g) (by norm_num)

theorem right_ae (g : G) (f : Square μ) :
    ((right μ).act g f : G → ℝ) =ᵐ[μ] fun x => f (x*g) := translate_ae μ g f

end Sobolev
end QINilpotent.PaperII
