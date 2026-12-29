module

public import QINilpotent.PaperI.EstimateFR.Transpose
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The distributional equation on positive times gives the pointwise
one-time derivative after transposition. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c) (X : ι → L)
    {P : Operator ι} {s : ℝ → 𝓢(L, ℝ)}
    (hs : ContDiffOn ℝ ∞ (joint s) (future L))

include hs

theorem pointwise
    (hw : ∀ φ : TimeTest e, (∫ p, φ.transpose H.central X P p * joint s p ∂ν.prod volume) = 0) :
    EqOn (fun p => spatial H.central X P s p + time (joint s) p) (fun _ => 0) (future L) := by
  let f := fun p => spatial H.central X P s p + time (joint s) p
  have hc : ContinuousOn f (future L) :=
    (spatial_smooth H.central X P future_open hs).continuousOn.add
      (smooth_time hs).continuousOn
  have hv : LocallyIntegrableOn f (future L) (ν.prod volume) :=
    hc.locallyIntegrableOn future_open.measurableSet
  have hz : ∀ᵐ p ∂ν.prod volume, p ∈ future L → f p = 0 := by
    refine future_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hv ?_
    intro g hg hk ht
    obtain ⟨φ,rfl⟩ := TimeTest.all (e := e) g hg hk ht
    exact (transpose_ibp ν H X hs φ P).symm.trans (hw φ)
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' future_open.measurableSet).mpr hz)
    future_open hc continuousOn_const

theorem heat_derivative
    (hw : ∀ φ : TimeTest e, (∫ p, φ.transpose H.central X P p * joint s p ∂ν.prod volume) = 0)
    (x : L) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r => s r x) (-(onS H.central X P (s t) x)) t := by
  have m : (x,t) ∈ future L := ht
  have h := pointwise ν H X hs hw m
  have eq : -(onS H.central X P (s t) x) = time (joint s) (x,t) :=
    (eq_neg_of_add_eq_zero_right h).symm
  rw [eq]
  have d := ((hs.differentiableOn (by simp)).differentiableAt
    (future_open.mem_nhds m)).hasFDerivAt
  have k : HasDerivAt (fun r => (x,r)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt (l := joint s) (f := fun r => (x,r)) t d k

end Heat

end QINilpotent.PaperI.Estimates
