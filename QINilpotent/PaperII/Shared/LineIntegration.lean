module

public import QINilpotent.PaperII.Shared.ShiftDerivatives
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Regularity of the contact equations used in red:shift. After the
uncontrolled derivative terms cancel, integration on typical lines
extends the identities to every parallel line by continuity. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter intervalIntegral

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem line_integral {f d : ℝ → Z} {t : ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 t) (hd : Continuous d)
    (he : ∀ᵐ s : ℝ, HasDerivAt f (d s) s) :
    f t - f 0 = ∫ s in (0 : ℝ)..t, d s := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  have ac := L.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  rw [map_sub, ← L.intervalIntegral_comp_comm (hd.intervalIntegrable _ _)]
  refine ac.integral_deriv_eq_sub.symm.trans ?_
  apply intervalIntegral.integral_congr_ae
  exact he.mono fun s hs _ => (L.hasFDerivAt.comp_hasDerivAt s hs).deriv

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [MeasurableSpace G] {μ : Measure G} [IsOpenPosMeasure μ]

def aeAlongDeriv (μ : Measure G) (P : Horizontal e D V) (f : G → Z) (v : V) (d : G → Z) : Prop :=
  ∀ᵐ x ∂μ, (∀ t, AbsolutelyContinuousOnInterval (fun s : ℝ => f (x * P.lift (s • v))) 0 t) ∧
    ∀ᵐ t : ℝ, HasDerivAt (fun s : ℝ => f (x * P.lift (s • v))) (d (x * P.lift (t • v))) t

theorem aeAlongDeriv.upgrade {f d : G → Z} {v : V} (ha : aeAlongDeriv μ P f v d)
    (hf : Continuous f) (hd : Continuous d) : alongDeriv P f v d := by
  let l (s : ℝ) := P.lift (s • v)
  have hl : Continuous l := by
    simp only [l,Horizontal.lift,map_smul]
    exact e.exp.continuous.comp (continuous_id.smul continuous_const)
  let F (x : G) (s : ℝ) := f (x * l s)
  let R (x : G) (s : ℝ) := d (x * l s)
  have cR : Continuous (Function.uncurry R) :=
    hd.comp (continuous_fst.mul (hl.comp continuous_snd))
  have c (x : G) : Continuous (R x) := hd.comp (continuous_const.mul hl)
  have eq (x : G) (t : ℝ) : F x t - F x 0 = ∫ s in (0 : ℝ)..t, R x s := by
    have cf (s : ℝ) : Continuous (fun y => F y s) :=
      hf.comp (continuous_id.mul continuous_const)
    have closed := isClosed_eq ((cf t).sub (cf 0))
      (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cR 0 t)
    apply closure_minimal _ closed ((dense_of_ae ha) x)
    exact fun y hy => line_integral (hy.1 t) (c y) hy.2
  intro x t
  have ih := integral_hasDerivAt_right ((c x).intervalIntegrable 0 t)
    (c x).aestronglyMeasurable.stronglyMeasurableAtFilter (c x).continuousAt
  apply (ih.const_add (F x 0)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    change F x s = F x 0 + _
    rw [← eq, add_sub_cancel]

end QINilpotent.PaperII
