module

public import QINilpotent.PaperII.Weak.LocalPairing
public import QINilpotent.PaperII.Forms.LocalField
public import QINilpotent.PaperII.Shared.ParallelLines

/-! A vanishing weak derivative gives invariance on almost every flow line.
The measurable representative used to interchange the quantifiers drops
out of the conclusion. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

open Weak
variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {v : L} {u : G → ℝ}
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ]

def annihilates (μ : Measure G) (e : ExpChart G L) (v : L) (u : G → ℝ) : Prop :=
  ∀ φ : Kernel e, (∫ y, field e v φ.val y * u y ∂μ) = 0

theorem annihilates.shift_eq [IsMulRightInvariant μ] (law : smoothLaw e)
    (hu : LocalField μ u) (h : annihilates μ e v u) (t : ℝ) :
    ∀ᵐ y ∂μ, u (y * e.exp (t • v)) = u y := by
  have hw := hu.precomp (continuous_id.mul (continuous_const (y := e.exp (t • v))))
    (quasiMeasurePreserving_mul_right μ _)
  apply test_pairings_ext (e := e) hw.integrable hu.integrable
  intro φ
  have eq (s : ℝ) : HasDerivAt (fun r => ∫ y, (Weak.shift law v r φ).val y * u y ∂μ) 0 s := by
    have d := moving_local law v φ hu.integrable s
    rwa [← shift_commute,testField_val,h _,neg_zero] at d
  have c := is_const_of_deriv_eq_zero (fun s => (eq s).differentiableAt)
    (fun s => (eq s).deriv) t 0
  rw [shift_zero] at c
  refine Eq.trans ?_ c
  simpa only [shift_val,undo] using!
    (integral_mul_right_eq_self (μ := μ) (fun y => (Weak.shift law v t φ).val y * u y)
      (e.exp (t • v)))

theorem annihilates.flow_eq [IsMulRightInvariant μ] (law : smoothLaw e)
    (hu : LocalField μ u) (h : annihilates μ e v u) :
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, u (x * e.exp (t • v)) = u x := by
  let l (t : ℝ) := e.exp (t • v)
  have ml : Measurable l := (e.exp.continuous.comp (continuous_id.smul continuous_const)).measurable
  let m := hu.measurable.aemeasurable
  let w := m.mk u
  have mw : Measurable w := m.measurable_mk
  have full : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, w (x * l t) = w x := by
    refine (ae_ae_comm (p := fun x t => w (x * l t) = w x)
      (measurableSet_eq_fun (mw.comp (measurable_fst.mul (ml.comp measurable_snd)))
        (mw.comp measurable_fst))).mpr ?_
    filter_upwards with t
    filter_upwards [h.shift_eq law hu t, m.ae_eq_mk,
      (quasiMeasurePreserving_mul_right μ (l t)).ae m.ae_eq_mk] with x hx h1 h2
    exact h2.symm.trans (hx.trans h1)
  filter_upwards [full,m.ae_eq_mk,parallel_ae ml m.ae_eq_mk] with x hx h1 h2
  filter_upwards [hx,h2] with t ht ht'
  exact ht'.trans (ht.trans h1.symm)

end QINilpotent.PaperII.Assignment
